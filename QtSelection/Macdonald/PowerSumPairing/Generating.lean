module

public import QtSelection.Macdonald.PowerSumPairing.Orthogonality

/-!
# Expansion of the Macdonald generating functions in power sums

The one-alphabet version of the kernel calculation expands each (g_d)
in the power sums, with the same coefficients as the two-alphabet kernel.
-/

@[expose] public section

noncomputable section

open Finset

namespace QtSelection.Macdonald

open MvPolynomial

variable {K : Type*} [Field K] [CharZero K]

/-- The exponent of the generating series of the symmetric polynomials `g_d`. -/
def generatingMacdonaldGExponent (N : ℕ) (q t : K) : PowerSeries (MvPolynomial (Fin N) K) :=
  PowerSeries.mk fun n ↦ C (PowerSeries.coeff n (generatingExponent q t)) * psum (Fin N) K n

omit [CharZero K] in
private theorem generatingMacdonaldGExponent_constantCoeff (N : ℕ) (q t : K) :
    PowerSeries.constantCoeff (generatingMacdonaldGExponent N q t) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, generatingMacdonaldGExponent,
    PowerSeries.coeff_mk, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_generatingExponent, map_zero, zero_mul]

/-- The generating series of the symmetric polynomials `g_d` equals its weighted exponential. -/
theorem mk_macdonaldG_eq_powerSumExp (N : ℕ) (q t : K)
    (hq : ∀ r : ℕ, 1 - q ^ (r + 1) ≠ 0) :
    PowerSeries.mk (macdonaldG (Fin N) q t) = seriesExp (generatingMacdonaldGExponent N q t) := by
  let mapped := PowerSeries.map (C : K →+* MvPolynomial (Fin N) K) (generatingExponent q t)
  have hconst : PowerSeries.constantCoeff mapped = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_generatingExponent, map_zero]
  have hconst' (i : Fin N) :
      PowerSeries.constantCoeff (PowerSeries.rescale (X i) mapped) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hconst]
  have hsum : generatingMacdonaldGExponent N q t =
      ∑ i : Fin N, PowerSeries.rescale (X i) mapped := by
    refine PowerSeries.ext fun n ↦ ?_
    simp only [generatingMacdonaldGExponent, PowerSeries.coeff_mk, map_sum,
      PowerSeries.coeff_rescale, mapped, PowerSeries.coeff_map, psum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hsum, seriesExp_sum _ _ (fun i _ ↦ hconst' i), mk_macdonaldG_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [seriesExp_rescale _ _ hconst]
  change _ = PowerSeries.rescale (X i)
    (seriesExp (PowerSeries.map (C : K →+* MvPolynomial (Fin N) K) (generatingExponent q t)))
  rw [← map_seriesExp _ _ (constantCoeff_generatingExponent q t),
    ← generatingSeries_eq_seriesExp q t hq]
  refine PowerSeries.ext fun n ↦ ?_
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
    generatingSeries]
  exact mul_comm _ _

/-- Each `g_d` expands as a weighted sum of the products of power sums. -/
theorem macdonaldG_eq_sum_powerSumPart (N d : ℕ) (q t : K)
    (hq : ∀ r : ℕ, 1 - q ^ (r + 1) ≠ 0) :
    macdonaldG (Fin N) q t d = ∑ rho : d.Partition,
      cauchyPartCoeff q t rho • psumPart (Fin N) K rho := by
  rw [← PowerSeries.coeff_mk d (macdonaldG (Fin N) q t),
    mk_macdonaldG_eq_powerSumExp N q t hq,
    coeff_seriesExp_eq_sum_partition _ (generatingMacdonaldGExponent_constantCoeff N q t) d]
  refine Finset.sum_congr rfl fun rho _ ↦ ?_
  simp only [generatingMacdonaldGExponent, PowerSeries.coeff_mk, cauchyPartCoeff,
    psumPart, prod_parts_by_multiplicity, smul_eq_C_mul, map_prod]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [IsScalarTower.algebraMap_eq ℚ K (MvPolynomial (Fin N) K), RingHom.comp_apply,
    algebraMap_eq, mul_pow, map_mul, map_pow]
  ring

end QtSelection.Macdonald
