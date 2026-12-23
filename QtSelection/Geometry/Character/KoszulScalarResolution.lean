import QtSelection.Geometry.Character.KoszulBaseChange
import QtSelection.Geometry.Character.KoszulTor
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# A Koszul resolution over the base ring of a projective algebra

If the algebra is projective over the base, restriction of scalars preserves
projectivity of the free Koszul terms. Exactness of restriction of scalars
then gives a projective resolution over the base and a computation of Tor.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory RingTheory.Sequence
open scoped TensorProduct

namespace QtSelection.Geometry.Koszul

universe u

private abbrev restriction (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    ModuleCat.{u} B ⥤ ModuleCat.{u} A := ModuleCat.restrictScalars (algebraMap A B)

variable (A : Type u) [CommRing A] {B : Type u} [CommRing B] [Algebra A B] {n : ℕ}

local notation "res" => restriction A B
local notation "shape" => ComplexShape.down ℕ

/-- The sequence quotient as a module over the base ring. -/
abbrev restrictedQuotient (a : Fin n → B) : ModuleCat.{u} A :=
  (res).obj (ModuleCat.of B (B ⧸ Ideal.span (Set.range (finEquations a))))

/-- The actual Koszul chain complex with scalars restricted to the base ring. -/
abbrev scalarComplex (a : Fin n → B) : ChainComplex (ModuleCat.{u} A) ℕ :=
  ((res).mapHomologicalComplex shape).obj (complex (finEquations a))

/-- Restriction of scalars retains the original subset differential. -/
@[simp]
theorem scalarComplex_d_succ (a : Fin n → B) (p : ℕ) :
    (scalarComplex A a).d (p + 1) p = (res).map (ModuleCat.ofHom (gradeBoundary (finEquations a) p)) := by
  change (res).map ((complex (finEquations a)).d (p + 1) p) = _
  rw [complex_d_succ]
  rfl

private theorem projective_restrictScalars_of_basis [Module.Projective A B]
    {P : ModuleCat.{u} B} {ι : Type*} (b : Module.Basis ι B P) : Projective ((res).obj P) := by
  classical
  let e : (res).obj P ≃ₗ[A] (ι →₀ B) :=
    { b.repr.toAddEquiv with
      map_smul' := fun c x ↦ by
        change b.repr ((algebraMap A B c) • (show P from x)) = c • b.repr (show P from x)
        rw [map_smul]
        ext i
        simp [Finsupp.smul_apply, Algebra.smul_def] }
  let : Module.Projective A (ι →₀ B) := Module.Projective.of_equiv' (finsuppLequivDFinsupp A).symm
  let : Module.Projective A ((res).obj P) := Module.Projective.of_equiv' e.symm
  infer_instance

/-- The actual augmentation after restriction of scalars. -/
def scalarAugmentationChainMap (a : Fin n → B) :
    scalarComplex A a ⟶ (ChainComplex.single₀ (ModuleCat.{u} A)).obj (restrictedQuotient A a) :=
  ((res).mapHomologicalComplex shape).map (augmentationChainMap (finEquations a)) ≫
    (HomologicalComplex.singleMapHomologicalComplex res shape 0).hom.app
      (ModuleCat.of B (B ⧸ Ideal.span (Set.range (finEquations a))))

@[simp]
theorem scalarAugmentationChainMap_f_zero (a : Fin n → B) :
    (scalarAugmentationChainMap A a).f 0 = (res).map (ModuleCat.ofHom (augmentation (finEquations a))) := by
  simp [scalarAugmentationChainMap, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
  rfl

/-- Weakly regular equations in an algebra that is projective over the base
ring give a projective resolution of the restricted quotient. -/
def scalarProjectiveResolutionOfIsWeaklyRegular [Module.Projective A B]
    (a : Fin n → B) (ha : IsWeaklyRegular B (List.ofFn a)) :
    ProjectiveResolution (restrictedQuotient A a) where
  complex := scalarComplex A a
  projective p := projective_restrictScalars_of_basis A (gradeBasis B (KoszulFin.{u} n) p)
  π := scalarAugmentationChainMap A a
  quasiIso := by
    let P := projectiveResolutionOfIsWeaklyRegular a ha
    change QuasiIso (((res).mapHomologicalComplex shape).map P.π ≫
      (HomologicalComplex.singleMapHomologicalComplex res shape 0).hom.app _)
    infer_instance

/-- Tensor over the base ring with the restricted Koszul complex. -/
abbrev scalarTensorComplex (a : Fin n → B) (M : ModuleCat.{u} A) :
    ChainComplex (ModuleCat.{u} A) ℕ :=
  ((tensorLeft M).mapHomologicalComplex shape).obj (scalarComplex A a)

/-- On simple tensors the differential applies the original Koszul boundary. -/
@[simp]
theorem scalarTensorComplex_d_tmul (a : Fin n → B) (M : ModuleCat.{u} A) (p : ℕ)
    (x : M) (z : (scalarComplex A a).X (p + 1)) :
    ((scalarTensorComplex A a M).d (p + 1) p).hom (x ⊗ₜ[A] z) =
      x ⊗ₜ[A] ((scalarComplex A a).d (p + 1) p).hom z := by
  change (M ◁ (scalarComplex A a).d (p + 1) p).hom (x ⊗ₜ[A] z) = _
  rw [ModuleCat.hom_whiskerLeft]
  rfl

/-- Tor over the base is the homology of the tensor of the restricted Koszul complex. -/
def torIsoScalarTensorComplexHomology [Module.Projective A B]
    (a : Fin n → B) (ha : IsWeaklyRegular B (List.ofFn a)) (M : ModuleCat.{u} A) (p : ℕ) :
    ((Tor (ModuleCat.{u} A) p).obj M).obj (restrictedQuotient A a) ≅
      (scalarTensorComplex A a M).homology p :=
  (scalarProjectiveResolutionOfIsWeaklyRegular A a ha).isoLeftDerivedObj (tensorLeft M) p

/-- The chain map induced by a map on coefficient modules. -/
abbrev scalarTensorComplexMap (a : Fin n → B) {M N : ModuleCat.{u} A} (f : M ⟶ N) :
    scalarTensorComplex A a M ⟶ scalarTensorComplex A a N :=
  (NatTrans.mapHomologicalComplex ((tensoringLeft (ModuleCat.{u} A)).map f) shape).app (scalarComplex A a)

/-- The Tor comparison is natural in the coefficient module. -/
@[reassoc]
theorem torIsoScalarTensorComplexHomology_hom_naturality [Module.Projective A B]
    (a : Fin n → B) (ha : IsWeaklyRegular B (List.ofFn a)) {M N : ModuleCat.{u} A} (f : M ⟶ N) (p : ℕ) :
    ((Tor (ModuleCat.{u} A) p).map f).app (restrictedQuotient A a) ≫
      (torIsoScalarTensorComplexHomology A a ha N p).hom =
    (torIsoScalarTensorComplexHomology A a ha M p).hom ≫
      HomologicalComplex.homologyMap (scalarTensorComplexMap A a f) p := by
  let P := scalarProjectiveResolutionOfIsWeaklyRegular A a ha
  let α := (tensoringLeft (ModuleCat.{u} A)).map f
  have h := P.leftDerived_app_eq α p
  change (NatTrans.leftDerived α p).app _ ≫ (P.isoLeftDerivedObj (tensorLeft N) p).hom = _
  rw [h]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- A compatible chain map induces the map in the quotient variable of Tor. -/
@[reassoc]
theorem torIsoScalarTensorComplexHomology_hom_naturality_quotient [Module.Projective A B] {m : ℕ}
    (a : Fin n → B) (ha : IsWeaklyRegular B (List.ofFn a))
    (b : Fin m → B) (hb : IsWeaklyRegular B (List.ofFn b)) (M : ModuleCat.{u} A) (p : ℕ)
    (g : restrictedQuotient A a ⟶ restrictedQuotient A b)
    (φ : scalarComplex A a ⟶ scalarComplex A b)
    (hφ : φ.f 0 ≫ (scalarAugmentationChainMap A b).f 0 = (scalarAugmentationChainMap A a).f 0 ≫ g) :
    ((Tor (ModuleCat.{u} A) p).obj M).map g ≫ (torIsoScalarTensorComplexHomology A b hb M p).hom =
    (torIsoScalarTensorComplexHomology A a ha M p).hom ≫
      HomologicalComplex.homologyMap ((tensorLeft M).mapHomologicalComplex shape |>.map φ) p :=
  ProjectiveResolution.isoLeftDerivedObj_hom_naturality g
    (scalarProjectiveResolutionOfIsWeaklyRegular A a ha) (scalarProjectiveResolutionOfIsWeaklyRegular A b hb)
    φ hφ (tensorLeft M) p

section BaseChange

variable (C : Type u) [CommRing C] [Algebra A C]

local notation "D" => B ⊗[A] C

/-- A Koszul term over the base-changed algebra, viewed as a module over the base. -/
abbrev scalarBaseChangedGrade (n p : ℕ) : ModuleCat.{u} A :=
  (restriction A D).obj (ModuleCat.of D (grade D (KoszulFin.{u} n) p))

/-- The base change of a restricted Koszul term is the corresponding term
over the tensor product algebra. -/
def scalarTensorGradeEquiv (a : Fin n → B) (p : ℕ) :
    (C ⊗[A] (scalarComplex A a).X p) ≃ₗ[A] scalarBaseChangedGrade (B := B) A C n p := by
  let V : ModuleCat A := (scalarComplex A a).X p
  let W : ModuleCat A := scalarBaseChangedGrade (B := B) A C n p
  letI : Module B V := inferInstanceAs (Module B (grade B (KoszulFin.{u} n) p))
  letI : IsScalarTower A B V := IsScalarTower.of_compHom A B V
  letI : Module D W := inferInstanceAs (Module D (grade D (KoszulFin.{u} n) p))
  letI : IsScalarTower A D W := IsScalarTower.of_compHom A D W
  let first := TensorProduct.comm A C V
  let second := (TensorProduct.AlgebraTensorModule.cancelBaseChange A B B V C).symm.restrictScalars A
  let third := (TensorProduct.comm B V D).restrictScalars A
  let basisChange : D ⊗[B] V ≃ₗ[D] W := gradeBaseChangeEquiv (R := B) (ι := KoszulFin.{u} n) D p
  exact first.trans (second.trans (third.trans (basisChange.restrictScalars A)))

/-- On a simple tensor the isomorphism extends the ring of coefficients of the equations. -/
@[simp]
theorem scalarTensorGradeEquiv_tmul (a : Fin n → B) (p : ℕ) (x : C) (z : (scalarComplex A a).X p) :
    scalarTensorGradeEquiv A C a p (x ⊗ₜ[A] z) =
      ((1 : B) ⊗ₜ[A] x : D) • (gradeCoefficientMap D p z : grade D (KoszulFin.{u} n) p) := by
  let d : D := (1 : B) ⊗ₜ[A] x
  let zB : grade B (KoszulFin.{u} n) p := z
  have hz : d ⊗ₜ[B] zB = d • ((1 : D) ⊗ₜ[B] zB) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  change gradeBaseChangeEquiv (R := B) (ι := KoszulFin.{u} n) D p (d ⊗ₜ[B] zB) = _
  rw [hz, map_smul, gradeBaseChangeEquiv_tmul_one]

set_option backward.isDefEq.respectTransparency false in
/-- After extension to a coefficient algebra, the restricted resolution is
the Koszul complex of the base-changed equations. -/
def scalarTensorComplexIsoBaseChange (a : Fin n → B) :
    scalarTensorComplex A a (ModuleCat.of A C) ≅ scalarComplex A (algebraMap B D ∘ a) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun p ↦ (scalarTensorGradeEquiv A C a p).toModuleIso) ?_
  intro i j hij
  have hi : j + 1 = i := hij
  subst i
  rw [scalarComplex_d_succ]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x z
  change gradeBoundary (finEquations (algebraMap B D ∘ a)) j
    (scalarTensorGradeEquiv A C a (j + 1) (x ⊗ₜ[A] z)) =
      scalarTensorGradeEquiv A C a j (((scalarTensorComplex A a (ModuleCat.of A C)).d (j + 1) j).hom (x ⊗ₜ[A] z))
  have hb : ((scalarComplex A a).d (j + 1) j).hom z = gradeBoundary (finEquations a) j z := by
    rw [scalarComplex_d_succ]
    rfl
  rw [scalarTensorGradeEquiv_tmul, scalarTensorComplex_d_tmul, hb]
  have h := scalarTensorGradeEquiv_tmul A C a j (show C from x)
    (show (scalarComplex A a).X j from gradeBoundary (finEquations a) j z)
  rw [h, map_smul, gradeCoefficientMap_gradeBoundary]
  rfl

@[simp]
theorem scalarTensorComplexIsoBaseChange_hom_f (a : Fin n → B) (p : ℕ) :
    ((scalarTensorComplexIsoBaseChange A C a).hom.f p).hom =
      (scalarTensorGradeEquiv A C a p).toLinearMap := rfl

end BaseChange

end QtSelection.Geometry.Koszul
