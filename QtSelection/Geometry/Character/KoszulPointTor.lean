import QtSelection.Geometry.Character.KoszulBaseChange
import QtSelection.Geometry.Character.KoszulExterior
import QtSelection.Geometry.Character.KoszulTor

/-!
# The fibre of a Koszul resolution

If the equations vanish in the coefficient algebra, all differentials of
the tensor complex vanish. For weakly regular equations this computes Tor
with the quotient as the exterior power of the coordinate module.
-/

noncomputable section

open scoped TensorProduct

universe u

namespace QtSelection.Geometry.Koszul

open CategoryTheory CategoryTheory.MonoidalCategory RingTheory.Sequence

variable {R : Type u} [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
variable {n : ℕ}

private theorem zero_gradeBoundary {ι : Type u} [LinearOrder ι] (p : ℕ) :
    gradeBoundary (0 : ι → A) p = 0 := by
  have hb : boundary (0 : ι → A) = 0 := by
    ext s r
    simp [basisBoundary, deleteCoefficient]
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  simp [hb]

/-- After tensoring with coefficients in which the equations vanish,
every differential in the Koszul complex is zero. -/
theorem tensorComplex_d_eq_zero_at_point (a : Fin n → R)
    (h : ∀ i, algebraMap R A (a i) = 0) (i j : ℕ) :
    (tensorComplex a (ModuleCat.of R A)).d i j = 0 := by
  by_cases hij : (ComplexShape.down ℕ).Rel i j
  · have hi : j + 1 = i := hij
    subst i
    apply ModuleCat.hom_ext
    rw [tensorComplex_d_hom]
    apply TensorProduct.ext'
    intro x z
    change x ⊗ₜ[R] gradeBoundary (finEquations a) j z = 0
    apply (gradeBaseChangeEquiv (R := R) (ι := KoszulFin.{u} n) A j).injective
    have hx (y : grade R (KoszulFin.{u} n) j) :
        x ⊗ₜ[R] y = x • ((1 : A) ⊗ₜ[R] y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have ha : (algebraMap R A ∘ finEquations a) = 0 := funext fun i ↦ h i.down
    rw [hx, map_zero, map_smul, gradeBaseChangeEquiv_tmul_one,
      gradeCoefficientMap_gradeBoundary, ha, zero_gradeBoundary, LinearMap.zero_apply, smul_zero]
  · exact (tensorComplex a (ModuleCat.of R A)).shape i j hij

/-- At a point of the zero locus, the homology of the tensor complex
identifies canonically with its term in the same degree. -/
def pointHomologyIsoTerm (a : Fin n → R) (h : ∀ i, algebraMap R A (a i) = 0) (p : ℕ) :
    (tensorComplex a (ModuleCat.of R A)).homology p ≅
      (tensorComplex a (ModuleCat.of R A)).X p :=
  (ShortComplex.LeftHomologyData.ofZeros ((tensorComplex a (ModuleCat.of R A)).sc p)
    (tensorComplex_d_eq_zero_at_point A a h _ _) (tensorComplex_d_eq_zero_at_point A a h _ _)).homologyIso

/-- Under the fibre homology identification, a chain map acts in degree
`p` by its component in degree `p`. -/
@[reassoc]
theorem pointHomologyIsoTerm_hom_naturality {m : ℕ} (a : Fin n → R) (b : Fin m → R)
    (ha : ∀ i, algebraMap R A (a i) = 0) (hb : ∀ i, algebraMap R A (b i) = 0)
    (φ : tensorComplex a (ModuleCat.of R A) ⟶ tensorComplex b (ModuleCat.of R A)) (p : ℕ) :
    HomologicalComplex.homologyMap φ p ≫ (pointHomologyIsoTerm A b hb p).hom =
      (pointHomologyIsoTerm A a ha p).hom ≫ φ.f p :=
  (ShortComplex.LeftHomologyMapData.ofZeros
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) p).map φ)
    (tensorComplex_d_eq_zero_at_point A a ha _ _) (tensorComplex_d_eq_zero_at_point A a ha _ _)
    (tensorComplex_d_eq_zero_at_point A b hb _ _) (tensorComplex_d_eq_zero_at_point A b hb _ _)).homologyMap_comm

/-- Tor with the quotient by weakly regular equations is the subset-basis
Koszul term over the coefficient algebra when the equations vanish there. -/
def torPointIsoGrade (a : Fin n → R) (ha : IsWeaklyRegular R (List.ofFn a))
    (h : ∀ i, algebraMap R A (a i) = 0) (p : ℕ) :
    ((Tor (ModuleCat.{u} R) p).obj (ModuleCat.of R A)).obj
        (ModuleCat.of R (R ⧸ Ideal.span (Set.range (finEquations a)))) ≅
      ModuleCat.of R (grade A (KoszulFin.{u} n) p) :=
  torIsoTensorComplexHomology a ha (ModuleCat.of R A) p ≪≫ pointHomologyIsoTerm A a h p ≪≫
    ((gradeBaseChangeEquiv (R := R) (ι := KoszulFin.{u} n) A p).restrictScalars R).toModuleIso

/-- The same computation presents the actual Tor object as the exterior
power over the coefficient algebra, viewed as a module over the base ring. -/
def torPointIsoExterior (a : Fin n → R) (ha : IsWeaklyRegular R (List.ofFn a))
    (h : ∀ i, algebraMap R A (a i) = 0) (p : ℕ) :
    ((Tor (ModuleCat.{u} R) p).obj (ModuleCat.of R A)).obj
        (ModuleCat.of R (R ⧸ Ideal.span (Set.range (finEquations a)))) ≅
      ModuleCat.of R (⋀[A]^p (KoszulFin.{u} n → A)) :=
  torPointIsoGrade A a ha h p ≪≫ ((gradeExteriorEquiv A (KoszulFin.{u} n) p).restrictScalars R).toModuleIso

end QtSelection.Geometry.Koszul
