module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.PowerSeries.Log
public import PartitionDivision.Macdonald.GPolynomial

/-!
# The Macdonald generating series as a formal exponential

The one-variable coefficient recurrence is equivalent to a multiplicative
q-difference equation. The weighted exponential satisfies the same equation,
which determines every coefficient over a field with generic q.
-/

@[expose] public section

noncomputable section

namespace QtSelection.Macdonald

open PowerSeries Finset

/-- Substitute a series into the formal exponential. We apply the operation to series with
zero constant coefficient. -/
def seriesExp {A : Type*} [CommRing A] [Algebra ℚ A] (f : PowerSeries A) : PowerSeries A :=
  (PowerSeries.exp A).subst f

private theorem exp_constantCoeff {A : Type*} [CommRing A] [Algebra ℚ A]
    {f : PowerSeries A} (hf : PowerSeries.constantCoeff f = 0) :
    PowerSeries.constantCoeff (seriesExp f) = 1 := by
  rw [seriesExp, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hf),
    finsum_eq_single _ 0]
  · simp
  · intro n hn
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hf, zero_pow hn, smul_zero]

private theorem series_eq_of_derivative_eq_mul {A : Type*} [CommRing A] [Algebra ℚ A]
    {f g m : PowerSeries A} (hf : (PowerSeries.derivative (R := A)) f = m * f)
    (hg : (PowerSeries.derivative (R := A)) g = m * g)
    (h₀ : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h₀
    | succ n =>
      have hcoeff : PowerSeries.coeff n (m * f) = PowerSeries.coeff n (m * g) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun ij hij ↦ ?_
        have hsum := Finset.mem_antidiagonal.mp hij
        rw [ih ij.2 (by omega)]
      have hf' := congrArg (PowerSeries.coeff n) hf
      have hg' := congrArg (PowerSeries.coeff n) hg
      rw [PowerSeries.coeff_derivative] at hf' hg'
      have hc := hf'.trans (hcoeff.trans hg'.symm)
      have hunit : IsUnit ((n : A) + 1) := by
        have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
        simpa only [map_add, map_natCast, map_one] using
          (isUnit_iff_ne_zero.mpr hne).map (algebraMap ℚ A)
      obtain ⟨u, hu⟩ := hunit
      rw [← hu] at hc
      simpa only [mul_assoc, Units.mul_inv, mul_one] using
        congrArg (fun x : A ↦ x * ↑u⁻¹) hc

/-- Formal exponentials turn addition into multiplication for series whose constant terms vanish. -/
theorem seriesExp_add {A : Type*} [CommRing A] [Algebra ℚ A]
    (f g : PowerSeries A) (hf : PowerSeries.constantCoeff f = 0)
    (hg : PowerSeries.constantCoeff g = 0) :
    seriesExp (f + g) = seriesExp f * seriesExp g := by
  have hder (p : PowerSeries A) (h : PowerSeries.constantCoeff p = 0) :
      PowerSeries.derivative (R := A) (seriesExp p) =
        PowerSeries.derivative (R := A) p * seriesExp p := by
    rw [seriesExp, PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' h),
      PowerSeries.derivative_exp]
    exact mul_comm _ _
  have hfg : PowerSeries.constantCoeff (f + g) = 0 := by simp [hf, hg]
  refine series_eq_of_derivative_eq_mul (m := PowerSeries.derivative (R := A) (f + g))
    (hder _ hfg) ?_ ?_
  · rw [Derivation.leibniz, hder f hf, hder g hg, map_add]
    simp only [smul_eq_mul]
    ring
  · rw [exp_constantCoeff hfg, map_mul, exp_constantCoeff hf, exp_constantCoeff hg, one_mul]

/-- Rescaling a formal exponential is equivalent to rescaling its exponent. -/
theorem seriesExp_rescale {A : Type*} [CommRing A] [Algebra ℚ A]
    (a : A) (f : PowerSeries A) (hf : PowerSeries.constantCoeff f = 0) :
    seriesExp (PowerSeries.rescale a f) = PowerSeries.rescale a (seriesExp f) := by
  unfold seriesExp
  rw [PowerSeries.rescale_eq_subst, PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' hf)
      (PowerSeries.HasSubst.smul_X' a)]

/-- The formal exponential commutes with changing coefficients. -/
theorem map_seriesExp {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (f : A →+* B) (g : PowerSeries A) (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.map f (seriesExp g) = seriesExp (PowerSeries.map f g) := by
  have h := PowerSeries.map_subst (τ := Unit) (h := f)
    (PowerSeries.HasSubst.of_constantCoeff_zero' hg) (PowerSeries.exp A)
  change PowerSeries.map f (seriesExp g) =
    (PowerSeries.map f (PowerSeries.exp A)).subst (PowerSeries.map f g) at h
  rw [PowerSeries.map_exp] at h
  exact h

/-- The formal exponential of a finite sum is the product of the exponentials. -/
theorem seriesExp_sum {A ι : Type*} [CommRing A] [Algebra ℚ A]
    (s : Finset ι) (f : ι → PowerSeries A)
    (h : ∀ i ∈ s, PowerSeries.constantCoeff (f i) = 0) :
    seriesExp (∑ i ∈ s, f i) = ∏ i ∈ s, seriesExp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [seriesExp, PowerSeries.subst_zero_eq_C_constantCoeff]
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, PowerSeries.constantCoeff (f j) = 0 :=
      fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.prod_insert hi, seriesExp_add, ih hs]
    · exact h i (Finset.mem_insert_self _ _)
    · exact (map_sum _ _ _).trans (Finset.sum_eq_zero hs)

private theorem seriesExp_scaledLog {A : Type*} [CommRing A] [Algebra ℚ A] (a : A) :
    seriesExp (PowerSeries.rescale (-a) (PowerSeries.log A)) = 1 - PowerSeries.C a * PowerSeries.X := by
  rw [seriesExp_rescale (-a) _ (PowerSeries.constantCoeff_log (A := A)), seriesExp,
    PowerSeries.subst_exp_log, map_add, map_one, PowerSeries.rescale_X, map_neg, neg_mul]
  simp [sub_eq_add_neg]

/-- The one-variable Macdonald generating series. -/
def generatingSeries {K : Type*} [Field K] (q t : K) : PowerSeries K :=
  PowerSeries.mk (MvPolynomial.macdonaldGCoeff q t)

/-- The exponent of the one-variable Macdonald generating series. -/
def generatingExponent {K : Type*} [Field K] (q t : K) : PowerSeries K :=
  PowerSeries.mk fun n ↦ ((1 - t ^ n) / (1 - q ^ n)) / (n : K)

@[simp]
theorem constantCoeff_generatingExponent {K : Type*} [Field K] (q t : K) :
    PowerSeries.constantCoeff (generatingExponent q t) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, generatingExponent, PowerSeries.coeff_mk]
  simp

private theorem coeff_scaledLog_succ {K : Type*} [Field K] [CharZero K] (a : K) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.rescale (-a) (PowerSeries.log K)) =
      - (a ^ (n + 1) / ((n + 1 : ℕ) : K)) := by
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_log, Nat.add_one_ne_zero, ite_false,
    map_div₀, map_pow, map_neg, map_one, map_natCast]
  rw [pow_succ (-1 : K) (n + 1), neg_pow]
  have hneg : (-1 : K) ^ (n + 1) * (-1) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
  calc
    (-1 : K) ^ (n + 1) * a ^ (n + 1) * ((-1) ^ (n + 1) * (-1) / ((n + 1 : ℕ) : K)) =
        ((-1 : K) ^ (n + 1) * (-1) ^ (n + 1)) * (a ^ (n + 1) * (-1) / ((n + 1 : ℕ) : K)) := by
      ring
    _ = _ := by rw [hneg, one_mul, mul_neg_one, neg_div]

private theorem generatingExponent_qshift {K : Type*} [Field K] [CharZero K]
    (q t : K) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0) :
    PowerSeries.rescale q (generatingExponent q t) + PowerSeries.rescale (-t) (PowerSeries.log K) =
      generatingExponent q t + PowerSeries.rescale (-1) (PowerSeries.log K) := by
  ext n
  cases n with
  | zero => simp only [map_add, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_generatingExponent,
      PowerSeries.constantCoeff_log, add_zero]
  | succ n =>
    rw [map_add, map_add, PowerSeries.coeff_rescale (generatingExponent q t),
      coeff_scaledLog_succ, coeff_scaledLog_succ]
    simp only [generatingExponent, PowerSeries.coeff_mk, one_pow]
    have hn : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
    field_simp [hq n, hn]
    ring

private theorem qshift_seriesExp_generatingExponent {K : Type*} [Field K] [CharZero K]
    (q t : K) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0) :
    PowerSeries.rescale q (seriesExp (generatingExponent q t)) *
        (1 - PowerSeries.C t * PowerSeries.X) =
      seriesExp (generatingExponent q t) * (1 - PowerSeries.X) := by
  have hconst (a : K) (f : PowerSeries K) (h : PowerSeries.constantCoeff f = 0) :
      PowerSeries.constantCoeff (PowerSeries.rescale a f) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, h]
  rw [← seriesExp_rescale q _ (constantCoeff_generatingExponent q t), ← seriesExp_scaledLog t,
    show (1 - (PowerSeries.X : PowerSeries K)) = 1 - PowerSeries.C 1 * PowerSeries.X by simp,
    ← seriesExp_scaledLog (1 : K),
    ← seriesExp_add _ _ (hconst q _ (constantCoeff_generatingExponent q t))
      (hconst (-t) _ (PowerSeries.constantCoeff_log (A := K))),
    ← seriesExp_add _ _ (constantCoeff_generatingExponent q t)
      (hconst (-1) _ (PowerSeries.constantCoeff_log (A := K))),
    generatingExponent_qshift q t hq]

/-- The generating series is the exponential of its weighted one-variable exponent. -/
theorem generatingSeries_eq_seriesExp {K : Type*} [Field K] [CharZero K]
    (q t : K) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0) :
    generatingSeries q t = seriesExp (generatingExponent q t) := by
  let G := seriesExp (generatingExponent q t)
  have hshift := qshift_seriesExp_generatingExponent q t hq
  ext n
  induction n with
  | zero =>
    simpa only [generatingSeries, PowerSeries.coeff_mk, MvPolynomial.macdonaldGCoeff_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      (exp_constantCoeff (constantCoeff_generatingExponent q t)).symm
  | succ n ih =>
    have hh := congrArg (PowerSeries.coeff (n + 1)) hshift
    change PowerSeries.coeff (n + 1) (PowerSeries.rescale q G *
      (1 - PowerSeries.C t * PowerSeries.X)) =
      PowerSeries.coeff (n + 1) (G * (1 - PowerSeries.X)) at hh
    rw [mul_sub, mul_one, mul_sub, mul_one, map_sub, map_sub,
      ← mul_assoc, mul_comm (PowerSeries.rescale q G) (PowerSeries.C t),
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale] at hh
    have hrecur :
        (1 - q ^ (n + 1)) * PowerSeries.coeff (n + 1) G =
          (1 - t * q ^ n) * PowerSeries.coeff n G := by
      linear_combination -hh
    simp only [generatingSeries, PowerSeries.coeff_mk] at ih ⊢
    have hl := MvPolynomial.one_sub_pow_mul_macdonaldGCoeff_succ
      (fun r ↦ isUnit_iff_ne_zero.mpr (hq r)) t n
    change MvPolynomial.macdonaldGCoeff q t n = PowerSeries.coeff n G at ih
    rw [ih, ← hrecur] at hl
    exact mul_left_cancel₀ (hq n) hl

end QtSelection.Macdonald
