import QtSelection.Geometry.Character.KoszulPointTor
import QtSelection.Geometry.Character.KoszulExteriorBaseChange
import QtSelection.Geometry.Character.KoszulExteriorZeroAction
import QtSelection.Geometry.Character.TorPointTwist

/-!
# Equivariance of point Koszul Tor

A compatible matrix lifts a change of equation generators to their Koszul resolutions.
For an automorphism fixing the point, the lift applies the automorphism to the
subset coefficients before the matrix acts. The point Tor comparison then
intertwines the canonical quotient automorphism with the exterior power of the
specialized matrix.
-/

noncomputable section
set_option maxRecDepth 2000

open scoped TensorProduct

universe u

namespace QtSelection.Geometry.Koszul

open CategoryTheory CategoryTheory.MonoidalCategory RingTheory.Sequence

variable {R : Type u} [CommRing R] {n : ℕ}

local notation "L" => KoszulFin n
local notation "I(" a ")" => Ideal.span (Set.range (finEquations a))
local notation "T(" σ ")" => ModuleCat.restrictScalars (RingEquiv.toRingHom σ)
local notation "shape" => ComplexShape.down ℕ

/-- The Koszul chain map of a linear change of equation coordinates. -/
def complexMapOfCovector (a b : Fin n → R) (f : (L → R) →ₗ[R] L → R)
    (h : (coordinateCovector (finEquations b)).comp f = coordinateCovector (finEquations a)) :
    complex (finEquations a) ⟶ complex (finEquations b) where
  f p := ModuleCat.ofHom (gradeMap R L p f)
  comm' i j hij := by
    have hi : j + 1 = i := hij
    subst i
    rw [complex_d_succ, complex_d_succ]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact gradeBoundary_gradeMap_of_covector (finEquations a) (finEquations b) j f h z

/-- The linear quotient map induced by inclusion of the two equation ideals. -/
def equationQuotientMap (a b : Fin n → R) (h : I(a) ≤ I(b)) :
    ModuleCat.of R (R ⧸ I(a)) ⟶ ModuleCat.of R (R ⧸ I(b)) :=
  ModuleCat.ofHom (Ideal.Quotient.factorₐ R h).toLinearMap

theorem complexMapOfCovector_augmentation (a b : Fin n → R) (f : (L → R) →ₗ[R] L → R)
    (h : (coordinateCovector (finEquations b)).comp f = coordinateCovector (finEquations a))
    (hi : I(a) ≤ I(b)) :
    (complexMapOfCovector a b f h).f 0 ≫ ModuleCat.ofHom (augmentation (finEquations b)) =
      ModuleCat.ofHom (augmentation (finEquations a)) ≫ equationQuotientMap a b hi := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change grade R L 0 at z
  change Ideal.Quotient.mk I(b) (gradeZeroEquiv (gradeMap R L 0 f z)) =
    Ideal.Quotient.factor hi (Ideal.Quotient.mk I(a) (gradeZeroEquiv z))
  rw [gradeMap_zero, LinearMap.id_apply, Ideal.Quotient.factor_mk]

/-- A containment of equation ideals gives a matrix of equation relations. -/
theorem exists_equationMatrix_of_ideal_le (a b : Fin n → R) (h : I(a) ≤ I(b)) :
    ∃ M : Matrix L L R,
      (coordinateCovector (finEquations b)).comp
        (Matrix.toLin (Pi.basisFun R L) (Pi.basisFun R L) M) =
      coordinateCovector (finEquations a) := by
  classical
  have hr : LinearMap.range (coordinateCovector (finEquations b)) =
      (I(b) : Submodule R R) := Module.Basis.constr_range _ _
  have hgen (i : L) : ∃ v : L → R,
      coordinateCovector (finEquations b) v = finEquations a i := by
    apply LinearMap.mem_range.mp
    rw [hr]
    exact h (Ideal.subset_span ⟨i, rfl⟩)
  choose vectors hv using hgen
  let f := (Pi.basisFun R L).constr R vectors
  refine ⟨LinearMap.toMatrix (Pi.basisFun R L) (Pi.basisFun R L) f, ?_⟩
  rw [Matrix.toLin_toMatrix]
  apply (Pi.basisFun R L).ext
  intro i
  rw [LinearMap.comp_apply, coordinateCovector_apply_basis]
  exact (congrArg (coordinateCovector (finEquations b))
    (Module.Basis.constr_basis (Pi.basisFun R L) R vectors i)).trans (hv i)

variable (A : Type u) [CommRing A] [Algebra R A]

local notation "F" => tensorLeft (ModuleCat.of R A)

/-- A map of point-tensor modules is intertwined with an `A`-linear endomorphism
when this holds on pure tensors for the underlying `A`-linear equivalences. -/
private theorem comp_restrictScalars_hom_eq {N W X : Type u} [AddCommGroup N] [Module R N]
    [AddCommGroup W] [Module A W] [Module R W] [IsScalarTower R A W]
    [AddCommGroup X] [Module A X] [Module R X] [IsScalarTower R A X] {Z : ModuleCat.{u} R}
    (r : Z ⟶ ModuleCat.of R (A ⊗[R] N))
    (ψ : ModuleCat.of R (A ⊗[R] N) ⟶ ModuleCat.of R (A ⊗[R] N))
    (e : A ⊗[R] N ≃ₗ[A] W) (b : W ≃ₗ[A] X) (m : X →ₗ[A] X) (f : N → N)
    (hψ : ∀ x z, ψ.hom (x ⊗ₜ[R] z) = x ⊗ₜ[R] f z)
    (h : ∀ x z, b (e (x ⊗ₜ[R] f z)) = m (b (e (x ⊗ₜ[R] z)))) :
    r ≫ ψ ≫ (e.restrictScalars R).toModuleIso.hom ≫ (b.restrictScalars R).toModuleIso.hom =
      r ≫ (e.restrictScalars R).toModuleIso.hom ≫ (b.restrictScalars R).toModuleIso.hom ≫
        ModuleCat.ofHom (m.restrictScalars R) :=
  congrArg (r ≫ ·) (ModuleCat.hom_ext (TensorProduct.ext' fun x z ↦
    (congrArg (fun t ↦ b (e t)) (hψ x z)).trans (h x z)))

/-- On pure tensors, the matrix action on a Koszul term becomes the exterior
power of the specialized matrix. -/
private theorem pointExterior_apply_gradeMap (M : Matrix L L R) (p : ℕ) (x : A) (z : grade R L p) :
    gradeExteriorEquiv A L p (gradeBaseChangeEquiv A p
      (x ⊗ₜ[R] gradeMap R L p (Matrix.toLin (Pi.basisFun R L) (Pi.basisFun R L) M) z)) =
    exteriorPower.map p
      (Matrix.toLin (Pi.basisFun A L) (Pi.basisFun A L) (M.map (algebraMap R A)))
      (gradeExteriorEquiv A L p (gradeBaseChangeEquiv A p (x ⊗ₜ[R] z))) :=
  (congrArg (gradeExteriorEquiv A L p) (gradeBaseChangeEquiv_mapGrade A M p (x ⊗ₜ[R] z))).trans
    (gradeExteriorEquiv_gradeMap p
      (Matrix.toLin (Pi.basisFun A L) (Pi.basisFun A L) (M.map (algebraMap R A)))
      (gradeBaseChangeEquiv A p (x ⊗ₜ[R] z)))

set_option backward.isDefEq.respectTransparency false in
/-- The exterior identification of Tor at a zero of weakly regular equations
takes a change-of-equations matrix to the exterior power of its reduction. -/
@[reassoc]
theorem torPointIsoExterior_hom_naturality_matrix (a b : Fin n → R)
    (hra : IsWeaklyRegular R (List.ofFn a)) (hrb : IsWeaklyRegular R (List.ofFn b))
    (ha : ∀ i, algebraMap R A (a i) = 0) (hb : ∀ i, algebraMap R A (b i) = 0)
    (M : Matrix L L R)
    (hM : (coordinateCovector (finEquations b)).comp
        (Matrix.toLin (Pi.basisFun R L) (Pi.basisFun R L) M) =
      coordinateCovector (finEquations a))
    (hi : I(a) ≤ I(b)) (p : ℕ) :
    ((Tor (ModuleCat.{u} R) p).obj (ModuleCat.of R A)).map (equationQuotientMap a b hi) ≫
        (torPointIsoExterior A b hrb hb p).hom =
      (torPointIsoExterior A a hra ha p).hom ≫
        ModuleCat.ofHom ((exteriorPower.map p
          (Matrix.toLin (Pi.basisFun A L) (Pi.basisFun A L)
            (M.map (algebraMap R A)))).restrictScalars R) := by
  let f := Matrix.toLin (Pi.basisFun R L) (Pi.basisFun R L) M
  let φ := complexMapOfCovector a b f hM
  let ψ : tensorComplex a (ModuleCat.of R A) ⟶ tensorComplex b (ModuleCat.of R A) :=
    ((tensorLeft (ModuleCat.of R A)).mapHomologicalComplex (ComplexShape.down ℕ)).map φ
  rw [torPointIsoExterior, torPointIsoGrade, torPointIsoExterior, torPointIsoGrade]
  simp only [Iso.trans_hom, Category.assoc]
  rw [torIsoTensorComplexHomology_hom_naturality_quotient_assoc a hra b hrb
    (ModuleCat.of R A) p (equationQuotientMap a b hi) φ
    (complexMapOfCovector_augmentation a b f hM hi)]
  rw [pointHomologyIsoTerm_hom_naturality_assoc A a b ha hb ψ p]
  have H := comp_restrictScalars_hom_eq A (N := grade R L p) (W := grade A L p)
    (X := ⋀[A]^p (L → A)) (pointHomologyIsoTerm A a ha p).hom (ψ.f p)
    (gradeBaseChangeEquiv (R := R) (ι := L) A p)
    (gradeExteriorEquiv A L p) _ (gradeMap R L p f) (fun _ _ ↦ rfl)
    (by exact pointExterior_apply_gradeMap A M p)
  exact congrArg (_ ≫ ·) H

/-- Apply the ring automorphism to every coefficient in a subset-basis term. -/
def gradeCoefficientTwist (σ : R ≃+* R) (p : ℕ) :
    ModuleCat.of R (grade R L p) ⟶ (T(σ)).obj (ModuleCat.of R (grade R L p)) := by
  let f := @gradeCoefficientMap R _ R _ σ.toRingHom.toAlgebra L p
  let X := ModuleCat.of R (grade R L p)
  let Y := (T(σ)).obj X
  exact @ModuleCat.ofHom R _ X Y X.isAddCommGroup X.isModule Y.isAddCommGroup Y.isModule f

@[simp]
theorem gradeCoefficientTwist_apply (σ : R ≃+* R) (p : ℕ) (z : grade R L p) :
    (gradeCoefficientTwist σ p z).val = Finsupp.mapRange σ (map_zero σ) z.val := rfl

/-- The coefficient twist is a chain map to the Koszul complex of the transported equations,
with the latter viewed as a module by restriction along the automorphism. -/
def complexCoefficientTwist (σ : R ≃+* R) (a : Fin n → R) :
    complex (finEquations a) ⟶
      ((T(σ)).mapHomologicalComplex (ComplexShape.down ℕ)).obj (complex (finEquations (σ ∘ a))) where
  f p := gradeCoefficientTwist σ p
  comm' i j hij := by
    have hi : j + 1 = i := hij
    subst i
    rw [Functor.mapHomologicalComplex_obj_d, complex_d_succ, complex_d_succ]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change grade R L (j + 1) at z
    change gradeBoundary (finEquations (σ ∘ a)) j (gradeCoefficientTwist σ (j + 1) z) =
      gradeCoefficientTwist σ j (gradeBoundary (finEquations a) j z)
    exact (@gradeCoefficientMap_gradeBoundary R _ R _ σ.toRingHom.toAlgebra L _
      (finEquations a) j z).symm

/-- The corresponding coefficient map on the quotient by the equations. -/
def equationQuotientTwist (σ : R ≃+* R) (a : Fin n → R) :
    ModuleCat.of R (R ⧸ I(a)) ⟶ (T(σ)).obj (ModuleCat.of R (R ⧸ I(σ ∘ a))) := by
  let g := Ideal.Quotient.lift I(a) ((Ideal.Quotient.mk I(σ ∘ a)).comp σ.toRingHom) (by
    have hi : I(a) ≤ RingHom.ker ((Ideal.Quotient.mk I(σ ∘ a)).comp σ.toRingHom) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
    exact fun _ hr ↦ hi hr)
  let X := ModuleCat.of R (R ⧸ I(a))
  let Y := (T(σ)).obj (ModuleCat.of R (R ⧸ I(σ ∘ a)))
  exact @ModuleCat.ofHom R _ X Y X.isAddCommGroup X.isModule Y.isAddCommGroup Y.isModule {
    g.toAddMonoidHom with
    map_smul' := fun r x ↦ by
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
      change g (Ideal.Quotient.mk I(a) (r * s)) =
        Ideal.Quotient.mk I(σ ∘ a) (σ r) * g (Ideal.Quotient.mk I(a) s)
      rw [(Ideal.Quotient.mk I(a)).map_mul, g.map_mul]
      rfl }

@[simp]
theorem equationQuotientTwist_apply_mk (σ : R ≃+* R) (a : Fin n → R) (r : R) :
    equationQuotientTwist σ a (Ideal.Quotient.mk I(a) r) = Ideal.Quotient.mk I(σ ∘ a) (σ r) := rfl

/-- The coefficient twist on the chain complex commutes with augmentation. -/
@[reassoc]
theorem complexCoefficientTwist_augmentation (σ : R ≃+* R) (a : Fin n → R) :
    (complexCoefficientTwist σ a).f 0 ≫
        (T(σ)).map (ModuleCat.ofHom (augmentation (finEquations (σ ∘ a)))) =
      ModuleCat.ofHom (augmentation (finEquations a)) ≫ equationQuotientTwist σ a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change grade R L 0 at z
  change Ideal.Quotient.mk I(σ ∘ a) (gradeZeroEquiv (gradeCoefficientTwist σ 0 z)) =
    equationQuotientTwist σ a (Ideal.Quotient.mk I(a) (gradeZeroEquiv z))
  rw [equationQuotientTwist_apply_mk]
  rfl

/-- The invariant ideal quotient carries the coefficient automorphism as a map
into the quotient with twisted scalar action. -/
def equationQuotientAutomorphism (σ : R ≃+* R) (a : Fin n → R) (hi : I(σ ∘ a) ≤ I(a)) :
    ModuleCat.of R (R ⧸ I(a)) ⟶ (T(σ)).obj (ModuleCat.of R (R ⧸ I(a))) :=
  equationQuotientTwist σ a ≫ (T(σ)).map (equationQuotientMap (σ ∘ a) a hi)

@[simp]
theorem equationQuotientAutomorphism_apply_mk (σ : R ≃+* R) (a : Fin n → R)
    (hi : I(σ ∘ a) ≤ I(a)) (r : R) :
    equationQuotientAutomorphism σ a hi (Ideal.Quotient.mk I(a) r) =
      Ideal.Quotient.mk I(a) (σ r) := rfl

/-- Lift the quotient automorphism to the Koszul resolution by a compatible
matrix of equation relations. -/
def complexAutomorphism (σ : R ≃+* R) (a : Fin n → R) (f : (L → R) →ₗ[R] L → R)
    (hf : (coordinateCovector (finEquations a)).comp f =
      coordinateCovector (finEquations (σ ∘ a))) :
    complex (finEquations a) ⟶
      ((T(σ)).mapHomologicalComplex (ComplexShape.down ℕ)).obj (complex (finEquations a)) :=
  complexCoefficientTwist σ a ≫
    ((T(σ)).mapHomologicalComplex (ComplexShape.down ℕ)).map (complexMapOfCovector (σ ∘ a) a f hf)

set_option backward.isDefEq.respectTransparency false in
theorem complexAutomorphism_augmentation (σ : R ≃+* R) (a : Fin n → R) (f : (L → R) →ₗ[R] L → R)
    (hf : (coordinateCovector (finEquations a)).comp f =
      coordinateCovector (finEquations (σ ∘ a))) (hi : I(σ ∘ a) ≤ I(a)) :
    (complexAutomorphism σ a f hf).f 0 ≫ (T(σ)).map (ModuleCat.ofHom (augmentation (finEquations a))) =
      ModuleCat.ofHom (augmentation (finEquations a)) ≫ equationQuotientAutomorphism σ a hi := by
  simp only [complexAutomorphism, equationQuotientAutomorphism, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f, Category.assoc]
  rw [← Functor.map_comp, complexMapOfCovector_augmentation (σ ∘ a) a f hf hi, Functor.map_comp,
    complexCoefficientTwist_augmentation_assoc]
  exact Category.assoc _ _ _

/-- At a point fixed by the automorphism, the coefficient twist becomes the identity
after specializing the coefficients of each subset. -/
theorem gradeCoefficientMap_gradeCoefficientTwist (σ : R ≃+* R)
    (hσ : ∀ r, algebraMap R A (σ r) = algebraMap R A r)
    (p : ℕ) (z : grade R L p) :
    gradeCoefficientMap A p (gradeCoefficientTwist σ p z) = gradeCoefficientMap A p z := by
  apply Subtype.ext
  ext s
  exact hσ (z.val s)

/-- A specialized equation matrix acts by its exterior power, since the
point evaluation fixes the transported coefficients. -/
private theorem pointExterior_apply_gradeAutomorphism (σ : R ≃+* R)
    (hσ : ∀ r, algebraMap R A (σ r) = algebraMap R A r)
    (M : Matrix L L R) (p : ℕ) (x : A) (z : grade R L p) :
    gradeExteriorEquiv A L p (gradeBaseChangeEquiv A p
      (x ⊗ₜ[R] gradeMap R L p
        (Matrix.toLin (Pi.basisFun R L) (Pi.basisFun R L) M) (gradeCoefficientTwist σ p z))) =
    exteriorPower.map p
      (Matrix.toLin (Pi.basisFun A L) (Pi.basisFun A L) (M.map (algebraMap R A)))
      (gradeExteriorEquiv A L p (gradeBaseChangeEquiv A p (x ⊗ₜ[R] z))) := by
  let w : grade R L p := gradeCoefficientTwist σ p z
  have hs : gradeBaseChangeEquiv A p (x ⊗ₜ[R] w) = gradeBaseChangeEquiv A p (x ⊗ₜ[R] z) := by
    rw [gradeBaseChangeEquiv_tmul, gradeBaseChangeEquiv_tmul]
    exact congrArg (x • ·) (gradeCoefficientMap_gradeCoefficientTwist A σ hσ p z)
  exact (pointExterior_apply_gradeMap A M p x w).trans (congrArg (fun t ↦ exteriorPower.map p
    (Matrix.toLin (Pi.basisFun A L) (Pi.basisFun A L) (M.map (algebraMap R A)))
    (gradeExteriorEquiv A L p t)) hs)

/-- Two comparison squares compose to the square of the composite endomorphisms. -/
private theorem comp_hom_eq_of_squares {C : Type*} [Category C] {X X' Y Y' : C}
    {u : X ⟶ X'} {v : X' ⟶ X} {r : X ⟶ Y} {r' : X' ⟶ Y'} {s : Y ⟶ Y'} {t : Y' ⟶ Y} {w : Y ⟶ Y}
    (hu : u ≫ r' = r ≫ s) (hv : v ≫ r = r' ≫ t) (hw : s ≫ t = w) : (u ≫ v) ≫ r = r ≫ w := by
  rw [Category.assoc, hv, reassoc_of% hu, hw]

/-- The actual action on point Tor is the quotient automorphism map followed
by the invariant-point identification of Tor over the twisted quotient. -/
def torPointAutomorphism (σ : R ≃+* R)
    (hσ : ∀ r, algebraMap R A (σ r) = algebraMap R A r)
    (a : Fin n → R) (hi : I(σ ∘ a) ≤ I(a)) (p : ℕ) :
    ((Tor (ModuleCat.{u} R) p).obj (ModuleCat.of R A)).obj (ModuleCat.of R (R ⧸ I(a))) ⟶
      ((Tor (ModuleCat.{u} R) p).obj (ModuleCat.of R A)).obj (ModuleCat.of R (R ⧸ I(a))) :=
  ((Tor (ModuleCat.{u} R) p).obj (ModuleCat.of R A)).map
      (equationQuotientAutomorphism σ a hi) ≫
    (torPointTwistNatIso A σ hσ p).hom.app (ModuleCat.of R (R ⧸ I(a)))

set_option backward.isDefEq.respectTransparency false in
/-- The canonical point Tor identification intertwines the automorphism with
the exterior action of its coefficient matrix on the specialized equations. -/
@[reassoc]
theorem torPointIsoExterior_hom_automorphism (σ : R ≃+* R)
    (hσ : ∀ r, algebraMap R A (σ r) = algebraMap R A r)
    (a : Fin n → R) (hr : IsWeaklyRegular R (List.ofFn a))
    (ha : ∀ i, algebraMap R A (a i) = 0) (hi : I(σ ∘ a) ≤ I(a)) (M : Matrix L L R)
    (hM : (coordinateCovector (finEquations a)).comp
        (Matrix.toLin (Pi.basisFun R L) (Pi.basisFun R L) M) =
      coordinateCovector (finEquations (σ ∘ a))) (p : ℕ) :
    torPointAutomorphism A σ hσ a hi p ≫ (torPointIsoExterior A a hr ha p).hom =
      (torPointIsoExterior A a hr ha p).hom ≫
        ModuleCat.ofHom ((exteriorPower.map p
          (Matrix.toLin (Pi.basisFun A L) (Pi.basisFun A L)
            (M.map (algebraMap R A)))).restrictScalars R) := by
  let P := projectiveResolutionOfIsWeaklyRegular a hr
  let P' := (T(σ)).mapProjectiveResolution P
  let g := equationQuotientAutomorphism σ a hi
  let f := Matrix.toLin (Pi.basisFun R L) (Pi.basisFun R L) M
  let φ := complexAutomorphism σ a f hM
  let G := (F).mapHomologicalComplex shape
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) shape p
  let τ := pointTensorComplexTwistIso A σ hσ (complex (finEquations a))
  let ψ : tensorComplex a (ModuleCat.of R A) ⟶ tensorComplex a (ModuleCat.of R A) :=
    G.map φ ≫ τ.hom
  have hφ : φ.f 0 ≫ P'.π.f 0 = P.π.f 0 ≫ g := by
    change φ.f 0 ≫ ((T(σ)).mapProjectiveResolution P).π.f 0 = P.π.f 0 ≫ g
    rw [pointTwistProjectiveResolution_π_f_zero, show P.π.f 0 =
      ModuleCat.ofHom (augmentation (finEquations a)) from
        projectiveResolutionOfIsWeaklyRegular_π_f_zero a hr]
    exact complexAutomorphism_augmentation σ a f hM hi
  have hact : torPointAutomorphism A σ hσ a hi p ≫
        (torIsoTensorComplexHomology a hr (ModuleCat.of R A) p).hom =
      (torIsoTensorComplexHomology a hr (ModuleCat.of R A) p).hom ≫
        HomologicalComplex.homologyMap ψ p :=
    comp_hom_eq_of_squares
      (ProjectiveResolution.isoLeftDerivedObj_hom_naturality g P P' φ hφ F p)
      (torPointTwistNatIso_hom_app_eq A σ hσ P p) (H.map_comp (G.map φ) τ.hom).symm
  simp only [torPointIsoExterior, torPointIsoGrade, Iso.trans_hom, Category.assoc]
  rw [reassoc_of% hact, pointHomologyIsoTerm_hom_naturality_assoc A a a ha ha ψ p]
  have H := comp_restrictScalars_hom_eq A (N := grade R L p) (W := grade A L p)
    (X := ⋀[A]^p (L → A)) (pointHomologyIsoTerm A a ha p).hom (ψ.f p)
    (gradeBaseChangeEquiv (R := R) (ι := L) A p)
    (gradeExteriorEquiv A L p) _
    (fun z ↦ gradeMap R L p f (gradeCoefficientTwist σ p z)) (fun _ _ ↦ rfl)
    (pointExterior_apply_gradeAutomorphism A σ hσ M p)
  exact congrArg (_ ≫ ·) H

variable {ι : Type u} [DecidableEq ι] [Fintype ι]

/-- A coordinate vector of label `i` is sent to `w i` times the vector
of its new label. -/
def equationWeightedPermutationMatrix (ρ : Equiv.Perm ι) (w : ι → R) : Matrix ι ι R :=
  fun i j ↦ if i = ρ j then w j else 0

theorem equationWeightedPermutationMatrix_apply_basis (ρ : Equiv.Perm ι) (w : ι → R) (j : ι) :
    Matrix.toLin (Pi.basisFun R ι) (Pi.basisFun R ι) (equationWeightedPermutationMatrix ρ w)
      (Pi.basisFun R ι j) = w j • Pi.basisFun R ι (ρ j) := by
  rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one]
  ext i
  by_cases h : i = ρ j <;> simp [equationWeightedPermutationMatrix, Pi.basisFun_apply, h]

omit [Fintype ι] in
@[simp]
theorem equationWeightedPermutationMatrix_map {A : Type u} [CommRing A] (f : R →+* A)
    (ρ : Equiv.Perm ι) (w : ι → R) :
    (equationWeightedPermutationMatrix ρ w).map f = equationWeightedPermutationMatrix ρ (f ∘ w) := by
  ext i j
  by_cases h : i = ρ j <;> simp [equationWeightedPermutationMatrix, h, Matrix.map_apply]

theorem ideal_le_of_equations_weightedPermutation (σ : R ≃+* R) (a : Fin n → R)
    (ρ : Equiv.Perm L) (w : L → R)
    (hw : ∀ i, σ (finEquations a i) = w i • finEquations a (ρ i)) :
    I(σ ∘ a) ≤ I(a) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change σ (finEquations a i) ∈ I(a)
  rw [hw]
  exact Submodule.smul_mem _ _ (Ideal.subset_span ⟨ρ i, rfl⟩)

end QtSelection.Geometry.Koszul
