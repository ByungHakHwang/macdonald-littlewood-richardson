module

public import PartitionDivision.Macdonald.SelfAdjoint
public import QtSelection.Macdonald.PowerSumPairing.Series

/-!
# The power-sum form of the finite Macdonald kernel

The Macdonald pairing is represented by its Cauchy kernel. In two finite
alphabets this kernel is the exponential of a sum of products of power sums.
-/

@[expose] public section

noncomputable section

open Finset

namespace QtSelection.Macdonald

open MvPolynomial

variable {K : Type*} [Field K] [CharZero K]

/-- The weighted sum of power-sum products in the exponent of the Cauchy kernel. -/
def cauchyExponent (N : ℕ) (q t : K) : PowerSeries (MvPolynomial (Fin N ⊕ Fin N) K) :=
  PowerSeries.mk fun n ↦
    C (PowerSeries.coeff n (generatingExponent q t)) *
      rename Sum.inl (psum (Fin N) K n) * rename Sum.inr (psum (Fin N) K n)

omit [CharZero K] in
private theorem cauchyExponentFactor_constantCoeff {N : ℕ} (q t : K) (i j : Fin N) :
    PowerSeries.constantCoeff
        (PowerSeries.rescale (monomial (macdonaldKernelExponent (Fin N) i j) 1)
          (PowerSeries.map (C : K →+* MvPolynomial (Fin N ⊕ Fin N) K)
            (generatingExponent q t))) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_generatingExponent, map_zero]

private theorem macdonaldKernelFactorU_eq_seriesExp {N : ℕ} (q t : K)
    (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0) (i j : Fin N) :
    macdonaldKernelFactorU q t i j =
      seriesExp (PowerSeries.rescale (monomial (macdonaldKernelExponent (Fin N) i j) 1)
        (PowerSeries.map (C : K →+* MvPolynomial (Fin N ⊕ Fin N) K)
          (generatingExponent q t))) := by
  have h₀ : PowerSeries.constantCoeff
      (PowerSeries.map (C : K →+* MvPolynomial (Fin N ⊕ Fin N) K) (generatingExponent q t)) =
      0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_generatingExponent, map_zero]
  rw [seriesExp_rescale _ _ h₀, ← map_seriesExp _ _ (constantCoeff_generatingExponent q t),
    ← generatingSeries_eq_seriesExp q t hq]
  refine PowerSeries.ext fun n ↦ ?_
  rw [macdonaldKernelFactorU, PowerSeries.coeff_mk, PowerSeries.coeff_rescale,
    PowerSeries.coeff_map, generatingSeries, PowerSeries.coeff_mk, monomial_pow, one_pow,
    mul_comm, C_mul_monomial, mul_one]

omit [CharZero K] in
private theorem variablePair_pow {N : ℕ} (i j : Fin N) (n : ℕ) :
    (monomial (macdonaldKernelExponent (Fin N) i j) (1 : K)) ^ n =
      X (Sum.inl i) ^ n * X (Sum.inr j) ^ n := by
  rw [macdonaldKernelExponent, ← one_mul (1 : K), ← monomial_mul_monomial, ← X, ← X, mul_pow]

omit [CharZero K] in
private theorem cauchyExponent_eq_sum (N : ℕ) (q t : K) :
    cauchyExponent N q t = ∑ i : Fin N, ∑ j : Fin N,
      PowerSeries.rescale (monomial (macdonaldKernelExponent (Fin N) i j) 1)
        (PowerSeries.map (C : K →+* MvPolynomial (Fin N ⊕ Fin N) K)
          (generatingExponent q t)) := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [cauchyExponent, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_rescale,
    PowerSeries.coeff_map, variablePair_pow, psum, map_pow, rename_X]
  conv_lhs =>
    lhs
    rw [Finset.mul_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The finite Macdonald Cauchy kernel equals the exponential of the power-sum series. -/
theorem macdonaldKernelU_eq_powerSumExp (N : ℕ) (q t : K)
    (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0) :
    macdonaldKernelU (N := N) q t = seriesExp (cauchyExponent N q t) := by
  rw [cauchyExponent_eq_sum, seriesExp_sum]
  · unfold macdonaldKernelU
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [seriesExp_sum]
    · exact Finset.prod_congr rfl fun j _ ↦ macdonaldKernelFactorU_eq_seriesExp q t hq i j
    · exact fun j _ ↦ cauchyExponentFactor_constantCoeff q t i j
  · intro i _
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ cauchyExponentFactor_constantCoeff q t i j

end QtSelection.Macdonald
