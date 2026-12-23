import QtSelection.Geometry.Character.KoszulComplex
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Base change of the subset-basis Koszul complex
-/

noncomputable section

open scoped TensorProduct

universe u

namespace QtSelection.Geometry.Koszul

variable {R : Type u} [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
variable {ι : Type u}

/-- The map on homogeneous Koszul terms sends each subset coefficient
through the algebra map. -/
def gradeCoefficientMap (p : ℕ) : grade R ι p →ₗ[R] grade A ι p where
  toFun z := ⟨Finsupp.mapRange (algebraMap R A) (map_zero _) z.val,
    (Finsupp.mem_supported' A _).mpr fun s hs ↦ by
      change algebraMap R A (z.val s) = 0
      rw [(Finsupp.mem_supported' R z.val).mp z.property s hs, map_zero]⟩
  map_add' x y := Subtype.ext (map_add (Finsupp.mapRange.linearMap (Algebra.linearMap R A)) x.val y.val)
  map_smul' c z := Subtype.ext (map_smul (Finsupp.mapRange.linearMap (Algebra.linearMap R A)) c z.val)

@[simp]
theorem gradeCoefficientMap_val (p : ℕ) (z : grade R ι p) :
    (gradeCoefficientMap A p z).val = Finsupp.mapRange (algebraMap R A) (map_zero _) z.val := rfl

@[simp]
theorem gradeCoefficientMap_basis (p : ℕ) (s : {s : Finset ι // s.card = p}) :
    gradeCoefficientMap A p (gradeBasis R ι p s) = gradeBasis A ι p s := by
  apply Subtype.ext
  simp only [gradeCoefficientMap_val, gradeBasis_val, Finsupp.mapRange_single, map_one]

/-- Scalar extension identifies the two Koszul terms by matching their subset bases. -/
def gradeBaseChangeEquiv (p : ℕ) : A ⊗[R] grade R ι p ≃ₗ[A] grade A ι p :=
  ((gradeBasis R ι p).baseChange A).equiv (gradeBasis A ι p) (Equiv.refl _)

theorem gradeBaseChangeEquiv_tmul_one (p : ℕ) (z : grade R ι p) :
    gradeBaseChangeEquiv A p ((1 : A) ⊗ₜ[R] z) = gradeCoefficientMap A p z := by
  let f := (gradeBaseChangeEquiv (R := R) (ι := ι) A p).restrictScalars R |>.toLinearMap
  have h : f.comp (TensorProduct.mk R A (grade R ι p) 1) = gradeCoefficientMap A p := by
    apply (gradeBasis R ι p).ext
    intro s
    change gradeBaseChangeEquiv A p ((1 : A) ⊗ₜ[R] gradeBasis R ι p s) = _
    rw [← Module.Basis.baseChange_apply, gradeBaseChangeEquiv, Module.Basis.equiv_apply, Equiv.refl_apply,
      gradeCoefficientMap_basis]
  exact DFunLike.congr_fun h z

/-- On each homogeneous Koszul degree the coefficient map is base change. -/
theorem isBaseChange_gradeCoefficientMap (p : ℕ) :
    IsBaseChange A (gradeCoefficientMap (R := R) (ι := ι) A p) :=
  IsBaseChange.of_equiv (gradeBaseChangeEquiv A p) (gradeBaseChangeEquiv_tmul_one A p)

variable (W : Submonoid R) [IsLocalization W A]

/-- Inverting scalars on the base ring localizes every homogeneous Koszul term. -/
instance isLocalizedModule_gradeCoefficientMap (p : ℕ) :
    IsLocalizedModule W (gradeCoefficientMap (R := R) (ι := ι) A p) :=
  (isLocalizedModule_iff_isBaseChange W A _).mpr (isBaseChange_gradeCoefficientMap A p)

variable [LinearOrder ι]

/-- Base change commutes with the Koszul differential in the subset basis. -/
theorem gradeCoefficientMap_gradeBoundary (a : ι → R) (p : ℕ) (z : grade R ι (p + 1)) :
    gradeCoefficientMap A p (gradeBoundary a p z) =
      gradeBoundary (algebraMap R A ∘ a) p (gradeCoefficientMap (R := R) A (p + 1) z) := by
  suffices h :
      (gradeCoefficientMap A p).comp (gradeBoundary a p) =
        ((gradeBoundary (algebraMap R A ∘ a) p).restrictScalars R).comp
          (gradeCoefficientMap A (p + 1)) from DFunLike.congr_fun h z
  apply (gradeBasis R ι (p + 1)).ext
  intro s
  apply Subtype.ext
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, gradeCoefficientMap_basis,
    gradeBoundary_coe, gradeBasis_val, boundary_single, one_smul, basisBoundary]
  rw [gradeCoefficientMap_val, gradeBoundary_coe, gradeBasis_val, boundary_single, one_smul,
    basisBoundary]
  change Finsupp.mapRange.linearMap (Algebra.linearMap R A) _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, Algebra.linearMap_apply,
    deleteCoefficient, map_mul, map_pow, map_neg, map_one, Function.comp_apply]

/-- The map obtained by localizing a Koszul differential is the Koszul
differential of the localized list. -/
theorem localized_gradeBoundary (a : ι → R) (p : ℕ) :
    IsLocalizedModule.map W (gradeCoefficientMap A (p + 1)) (gradeCoefficientMap A p)
      (gradeBoundary a p) = (gradeBoundary (algebraMap R A ∘ a) p).restrictScalars R := by
  apply IsLocalizedModule.linearMap_ext W (gradeCoefficientMap A (p + 1)) (gradeCoefficientMap A p)
  apply LinearMap.ext
  intro z
  rw [LinearMap.comp_apply, IsLocalizedModule.map_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, gradeCoefficientMap_gradeBoundary]

end QtSelection.Geometry.Koszul
