import QtSelection.Geometry.AffineFamily.ProjectiveDehomogenization

/-!
# Coordinate ratios on overlaps of projective charts
-/

noncomputable section

namespace QtSelection.Geometry.AffineFamily

open MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type*) {ι : Type*} [CommRing K] (i j : ι)

local notation "P" => MvPolynomial ι K
local notation "𝒜" => MvPolynomial.homogeneousSubmodule ι K
local notation "xi" => (X i : P)
local notation "xj" => (X j : P)
local notation "hXi" => projectiveCoordinate_mem_degreeOne K i
local notation "hXj" => projectiveCoordinate_mem_degreeOne K j
local notation "fromI" => awayMap (f := xi) 𝒜 hXj (rfl : xi * xj = xi * xj)
local notation "fromJ" => awayMap (f := xj) 𝒜 hXi (mul_comm xi xj)

/-- The ratio transition on a standard overlap is multiplication by the
coordinate of its other distinguished index. -/
theorem projectiveOverlap_ratio_transition (k : ι) :
    fromJ (projectiveCoordinateRatio K j k) * fromI (projectiveCoordinateRatio K i j) =
      fromI (projectiveCoordinateRatio K i k) := by
  apply HomogeneousLocalization.val_injective (Submonoid.powers (xi * xj))
  simp only [projectiveCoordinateRatio, val_mul, awayMap_mk, Away.val_mk, pow_one,
    Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  rw [Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_one, Submonoid.coe_mul, one_mul]
  ac_rfl

/-- Scalar constants have the same image from both affine charts. -/
theorem projectiveOverlap_constant (a : K) :
    fromI (projectiveChartConstant K i a) = fromJ (projectiveChartConstant K j a) := by
  apply HomogeneousLocalization.val_injective (Submonoid.powers (xi * xj))
  simp only [projectiveChartConstant, awayMap_mk, Away.val_mk, pow_zero, mul_one]

@[simp]
theorem projectiveCoordinateRatio_self :
    projectiveCoordinateRatio K i i = 1 := by
  apply HomogeneousLocalization.val_injective (Submonoid.powers xi)
  simp only [projectiveCoordinateRatio, Away.val_mk, pow_one, val_one,
    Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul, one_mul]

end QtSelection.Geometry.AffineFamily
