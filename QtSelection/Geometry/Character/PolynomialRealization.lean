import QtSelection.Geometry.Character.FrobeniusPairing
import QtSelection.Macdonald.PowerSumPairing.Orthogonality

/-!
# Realization of the power-sum character coordinates

The convolution is multiplication of finite symmetric polynomials. In
the stable range the diagonal pairing is the existing Macdonald form.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open MvPolynomial
open QtSelection.Macdonald

variable {K : Type*} [Field K]

/-- A power-sum expansion in the space of symmetric homogeneous polynomials. -/
def powerSumVectorExpansion (N : ℕ) {d : ℕ} (a : d.Partition → K) :
    TauCeti.symmetricHomogeneousSubmodule (Fin N) K d :=
  ∑ ρ, a ρ • powerSumVector N ρ

/-- The cycle multiplicity factors agree with the squared norm of the power-sum basis. -/
theorem partitionZ_mul_weight_eq_norm {d : ℕ} (q t : K) (ρ : d.Partition) :
    (partitionZ ρ : K) * powerSumPartsWeight q t ρ.parts = powerSumPartNorm q t ρ := by
  rw [powerSumPartNorm_eq_multiplicityFactor_mul, partitionZ_eq_prod_Icc]
  rfl

variable [CharZero K]

/-- The diagonal character pairing in power-sum coordinates coincides with the finite
Macdonald pairing after realization in a stable alphabet. -/
theorem diagonalPowerSumPairing_macdonald (N d : ℕ) (hd : d ≤ N) (q t : K)
    (hq : ∀ r : ℕ, 1 - q ^ (r + 1) ≠ 0)
    (hdet : IsUnit ((TauCeti.msymmBasis (Fin N) K d).det (macdonaldGFamily (Fin N) q t d)))
    (a b : d.Partition → K) :
    diagonalPowerSumPairing (fun ρ => powerSumPartsWeight q t ρ.parts) a b =
      macdonaldPairing hdet (powerSumVectorExpansion N a) (powerSumVectorExpansion N b) := by
  classical
  simp only [diagonalPowerSumPairing, powerSumVectorExpansion, map_sum, LinearMap.sum_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul, partitionZ_mul_weight_eq_norm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp_rw [macdonaldPairing_powerSumVector_eq N d hd q t hq hdet]
  simp [mul_ite, mul_left_comm]

end QtSelection.Geometry.Character
