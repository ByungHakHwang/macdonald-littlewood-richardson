import PartitionDivision.Macdonald.GPolynomial
import QtSelection.FirstOrder.Diagonal

/-!
# First-order coefficients of the one-variable Macdonald kernel

The coefficient of degree `n` is one on the diagonal. Its first-order correction
is the negative sum of the first `n` rational weights. The coefficient recursion
determines both components because its denominators are units on the diagonal.
-/

namespace QtSelection.Macdonald.KernelJet

open FirstOrder TrivSqZeroExt

local notation "x₀" => (RatFunc.X : DiagonalField)
local notation "q₀" => (parts x₀ 0)
local notation "t₀" => (parts x₀ x₀)

private theorem qJet_pow (n : ℕ) : q₀ ^ n = parts (x₀ ^ n) 0 := by
  change (inlHom DiagonalField DiagonalField x₀) ^ n = _
  rw [← map_pow]
  rfl

private theorem one_sub_qJet_pow_isUnit (n : ℕ) : IsUnit (1 - q₀ ^ (n + 1)) := by
  apply isUnit_iff_isUnit_fst.mpr
  rw [qJet_pow]
  simpa using isUnit_iff_ne_zero.mpr (one_sub_x_pow_ne_zero (n + 1) (Nat.succ_pos n))

private theorem binomial_step (n : ℕ) :
    (1 - q₀ ^ (n + 1)) * parts 1 (-weight (n + 1)) = 1 - t₀ * q₀ ^ n := by
  rw [qJet_pow (n + 1), qJet_pow n]
  apply TrivSqZeroExt.ext
  · simp [pow_succ']
  · simp only [DualNumber.snd_mul, fst_sub, snd_sub, fst_one, snd_one, parts_fst, parts_snd,
      zero_sub, neg_zero, mul_zero, zero_mul, add_zero, zero_add]
    rw [weight, ← pow_succ' x₀ n]
    have h := one_sub_x_pow_ne_zero (n + 1) (Nat.succ_pos n)
    field_simp [h]

/-- The diagonal first-order substitution into `(t;q)_n/(q;q)_n`. -/
theorem macdonaldGCoeff_jet (n : ℕ) :
    MvPolynomial.macdonaldGCoeff q₀ t₀ n =
      parts 1 (-∑ r ∈ Finset.Icc 1 n, weight r) := by
  induction n with
  | zero => apply TrivSqZeroExt.ext <;> simp
  | succ n ih =>
    have hstep :
        MvPolynomial.macdonaldGCoeff q₀ t₀ (n + 1) =
          parts 1 (-weight (n + 1)) * MvPolynomial.macdonaldGCoeff q₀ t₀ n := by
      apply (one_sub_qJet_pow_isUnit n).mul_right_inj.mp
      rw [MvPolynomial.one_sub_pow_mul_macdonaldGCoeff_succ one_sub_qJet_pow_isUnit,
        ← mul_assoc, binomial_step]
    rw [hstep, ih, Finset.sum_Icc_succ_top (a := 1) (b := n) (Nat.succ_pos n) weight]
    apply TrivSqZeroExt.ext
    · simp
    · simp [add_comm]

end QtSelection.Macdonald.KernelJet
