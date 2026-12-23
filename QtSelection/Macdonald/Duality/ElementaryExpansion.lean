module

public import QtSelection.Macdonald.Duality.Omega
public import PartitionDivision.Division.SymmetricFunction
public import PartitionDivision.Macdonald.GPolynomial

/-!
# Elementary specialization of the generating polynomial

At the auxiliary parameter choice (t=q^{-1}), the generating series
of the (g)-polynomials contains only squarefree monomials in each
homogeneous component. This gives the signed power-sum expansion of
elementary polynomials from the generating expansion, once the latter
has been expressed in power sums.
-/

@[expose] public section

namespace QtSelection.Macdonald

open MvPolynomial

variable {K : Type*} [Field K]

private theorem gCoeff_invParam_one (q : K) (hq : q ≠ 0) (h₁ : 1 - q ≠ 0) :
    macdonaldGCoeff q q⁻¹ 1 = -q⁻¹ := by
  rw [macdonaldGCoeff_succ, macdonaldGCoeff_zero, one_mul, pow_zero, mul_one, pow_one,
    Ring.inverse_eq_inv']
  field_simp
  ring

private theorem gCoeff_invParam_eq_zero (q : K) (hq : q ≠ 0) {n : ℕ} (hn : 1 < n) :
    macdonaldGCoeff q q⁻¹ n = 0 := by
  rw [macdonaldGCoeff_eq_prod_div]
  apply Finset.prod_eq_zero (i := 1) (Finset.mem_range.mpr hn)
  simp [inv_mul_cancel₀ hq]

theorem macdonaldG_invParam_eq_smul_esymm {σ : Type*} [Fintype σ] [DecidableEq σ]
    (q : K) (h₀ : q ≠ 0) (h₁ : 1 - q ≠ 0) (n : ℕ) :
    macdonaldG σ q q⁻¹ n = (-q⁻¹) ^ n • esymm σ K n := by
  ext d
  rw [coeff_macdonaldG, coeff_smul, PartitionDivision.coeff_esymm_eq_ite]
  by_cases hd : d.degree = n
  · simp only [hd, ite_true, and_true]
    by_cases hsq : ∀ i, d i ≤ 1
    · simp [hsq]
      have hterm (i : σ) : macdonaldGCoeff q q⁻¹ (d i) = (-q⁻¹) ^ d i := by
        have hi : d i = 0 ∨ d i = 1 := by have := hsq i; omega
        rcases hi with hi | hi
        · simp [hi]
        · simp [hi, gCoeff_invParam_one q h₀ h₁]
      simp only [hterm, Finset.prod_pow_eq_pow_sum]
      have hsum : (∑ i : σ, d i) = n := by
        simpa [Finsupp.degree_eq_sum, Finsupp.sum_fintype] using hd
      rw [hsum]
    · simp only [hsq, ite_false, smul_zero]
      obtain ⟨i, hi⟩ := not_forall.mp hsq
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (gCoeff_invParam_eq_zero q h₀ (Nat.lt_of_not_ge hi))
  · simp [hd]

theorem powerSumWeight_invParam (q : K) (hq : q ≠ 0) (r : ℕ) (hr : 1 - q ^ r ≠ 0) :
    powerSumWeight q⁻¹ q r = -((q⁻¹) ^ r) := by
  rw [powerSumWeight, inv_pow]
  field_simp [pow_ne_zero _ hq]
  ring

end QtSelection.Macdonald
