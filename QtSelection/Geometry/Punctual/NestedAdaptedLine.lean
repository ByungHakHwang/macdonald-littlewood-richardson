import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedPoint
import Mathlib.FieldTheory.IntermediateField.Basic

/-!
# The residual generator in the ordinary larger Ferrers frame
-/

noncomputable section

open Matrix

namespace QtSelection.Geometry.Punctual

open MonomialChart.Representable NestedCommutator

variable {R T ι : Type*} [CommRing R] [CommRing T] [Fintype ι] [DecidableEq ι]
variable {w : Option ι → ℕ × ℕ}
variable (A : AdaptedNestedPoint R w)

/-- The generator of the residual line with last coordinate one,
expressed in the larger monomial frame. -/
def adaptedResidualGenerator : Option ι → R :=
  (↑(shearFrame A.lastCoordinate) : Matrix (Option ι) (Option ι) R) *ᵥ Pi.single none 1

@[simp]
theorem adaptedResidualGenerator_none : adaptedResidualGenerator A none = 1 := by
  rw [adaptedResidualGenerator, shearFrame_mulVec]
  simp [padTop]

@[simp]
theorem adaptedResidualGenerator_some (i : ι) : adaptedResidualGenerator A (some i) = -A.lastCoordinate i := by
  rw [adaptedResidualGenerator, shearFrame_mulVec]
  simp [padTop]

private theorem mulVec_distinguished (M : linePreserving (R := R) (ι := ι)) :
    M.val *ᵥ Pi.single none 1 = lineScalar M • Pi.single none 1 := by
  rw [Matrix.mulVec_single_one]
  funext i
  cases i with
  | none =>
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    rfl
  | some i =>
    exact ((mem_linePreserving_iff M.val).mp M.property i).trans (by simp)

private theorem isNilpotent_linePreserving_of_conjugate {M : linePreserving (R := R) (ι := ι)}
    (U : (Matrix (Option ι) (Option ι) R)ˣ) (h : IsNilpotent (frameConjugation U⁻¹ M.val)) :
    IsNilpotent M := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, Subtype.ext ?_⟩
  change M.val ^ r = 0
  have h' := congrArg (frameConjugation U) ((map_pow (frameConjugation U⁻¹) M.val r).trans hr)
  rw [frameConjugation_inv_symm] at h'
  simpa [frameConjugation_apply] using h'

omit [CommRing T] in
/-- When the first coordinate operator is nilpotent, it kills the residual
generator of the larger normalized matrix point. -/
theorem adaptedResidualGenerator_killed_x [IsDomain R] (h : IsNilpotent A.largerPoint.x) :
    A.largerPoint.x *ᵥ adaptedResidualGenerator A = 0 := by
  let U := shearFrame A.lastCoordinate
  let e : Option ι → R := Pi.single none 1
  change frameConjugation U⁻¹ A.x.val *ᵥ ((↑U : Matrix (Option ι) (Option ι) R) *ᵥ e) = 0
  have hscalar : lineScalar A.x = 0 :=
    ((isNilpotent_linePreserving_of_conjugate U h).map lineScalar).eq_zero
  rw [frameConjugation_mulVec, inv_inv]
  have hu : (↑U⁻¹ : Matrix (Option ι) (Option ι) R) *ᵥ
      ((↑U : Matrix (Option ι) (Option ι) R) *ᵥ e) = e := by
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  rw [hu, mulVec_distinguished, hscalar, zero_smul, Matrix.mulVec_zero]

end QtSelection.Geometry.Punctual
