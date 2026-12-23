import QtSelection.Geometry.Character.OrderedMatchingScaleOverBase

/-!
# Inverse coefficient and coordinate changes on the ordered polynomial ring
-/

noncomputable section

open MvPolynomial

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

set_option quotPrecheck false

variable (K : Type u) [Field K] (R : Type u) [CommRing R] [Algebra K R]
variable (a b : Kˣ) (σ : R ≃ₐ[K] R) (n : ℕ)

local notation "x" => algebraMap K R (a : K)
local notation "y" => algebraMap K R (b : K)
local notation "xInv" => algebraMap K R (↑a⁻¹ : K)
local notation "yInv" => algebraMap K R (↑b⁻¹ : K)
local notation "p" => orderedPolynomialScaleOver n x y σ.toRingHom
local notation "q" => orderedPolynomialScaleOver n xInv yInv σ.symm.toRingHom

/-- Inverting the base map and each axis weight inverts the simultaneous
ordered polynomial change. -/
theorem orderedPolynomialScaleOver_comp_inverse :
    (q).comp p = RingHom.id (OrderedCoordinateRing R n) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change q (p (C r)) = C r
    rw [orderedPolynomialScaleOver_C, orderedPolynomialScaleOver_C]
    exact congrArg C (σ.symm_apply_apply r)
  · intro j
    change q (p (X j)) = X j
    rw [orderedPolynomialScaleOver_X, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      map_mul, orderedPolynomialScaleOver_C, orderedPolynomialScaleOver_X,
      Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul]
    have hWeight : σ.symm (CycleForm.pencilWeights x y j.2) *
        CycleForm.pencilWeights xInv yInv j.2 = 1 := by
      rcases j with ⟨i, j⟩
      cases j <;> simp only [CycleForm.pencilWeights, Bool.false_eq_true, ite_false, ite_true,
        AlgEquiv.commutes, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    change C (σ.symm (CycleForm.pencilWeights x y j.2) *
      CycleForm.pencilWeights xInv yInv j.2) * X j = X j
    rw [hWeight, map_one, one_mul]

end QtSelection.Geometry.MonomialChart.Atlas
