module

public import Mathlib.Data.Multiset.Bind
public import QtSelection.Macdonald.PowerSumPairing.Series

/-!
# Partition expansion of a formal exponential

The exponential of a series with zero constant term is a product of
exponentials of single powers. Its coefficient of degree (d) is a sum over
partitions of (d), with one factorial denominator per multiplicity.
-/

@[expose] public section

noncomputable section

namespace QtSelection.Macdonald

open PowerSeries Finset
open scoped Classical

private theorem coeff_pow_eq_of_coeff_eq {A : Type*} [CommSemiring A]
    {f g : PowerSeries A} {d : ℕ}
    (h : ∀ k ≤ d, PowerSeries.coeff k f = PowerSeries.coeff k g) (n : ℕ) :
    ∀ k ≤ d, PowerSeries.coeff k (f ^ n) = PowerSeries.coeff k (g ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro k hk
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hij
    rw [h ij.2 (by omega), ih ij.1 (by omega)]

private theorem coeff_seriesExp_eq_of_coeff_eq {A : Type*} [CommRing A] [Algebra ℚ A]
    {f g : PowerSeries A} {d : ℕ} (hf : PowerSeries.constantCoeff f = 0)
    (hg : PowerSeries.constantCoeff g = 0)
    (h : ∀ k ≤ d, PowerSeries.coeff k f = PowerSeries.coeff k g) :
    PowerSeries.coeff d (seriesExp f) = PowerSeries.coeff d (seriesExp g) := by
  rw [seriesExp, seriesExp, PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hf),
    PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hg)]
  exact finsum_congr fun n ↦ by rw [coeff_pow_eq_of_coeff_eq h n d le_rfl]

private theorem coeff_seriesExp_monomial {A : Type*} [CommRing A] [Algebra ℚ A]
    (a : A) (r d : ℕ) (hr : r ≠ 0) :
    PowerSeries.coeff d (seriesExp (PowerSeries.monomial r a)) =
      if r ∣ d then a ^ (d / r) * algebraMap ℚ A (1 / ((d / r).factorial : ℚ)) else 0 := by
  have hsx := PowerSeries.HasSubst.X_pow (R := A) hr
  have heq : seriesExp (PowerSeries.monomial r a) =
      (PowerSeries.rescale a (PowerSeries.exp A)).subst (PowerSeries.X ^ r) := by
    rw [PowerSeries.rescale_eq_subst,
      PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' a) hsx,
      PowerSeries.subst_smul hsx, PowerSeries.subst_X hsx, seriesExp,
      PowerSeries.monomial_eq_C_mul_X_pow, PowerSeries.smul_eq_C_mul]
  rw [heq, PowerSeries.coeff_subst_X_pow hr]
  simp

private def admissibleDegreeVectors (d : ℕ) : Finset (ℕ →₀ ℕ) :=
  ((Finset.Icc 1 d).finsuppAntidiag d).filter (fun f ↦ ∀ r ∈ Finset.Icc 1 d, r ∣ f r)

private theorem partition_image_finsuppAntidiag (d : ℕ) :
    (Finset.univ.image (Nat.Partition.toFinsuppAntidiag (n := d))) = admissibleDegreeVectors d := by
  ext f
  simp only [admissibleDegreeVectors, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨rho, _, rfl⟩
    exact ⟨rho.toFinsuppAntidiag_mem_finsuppAntidiag, fun r _ ↦ dvd_mul_left _ _⟩
  · rintro ⟨hf, hdvd⟩
    let I := Finset.Icc 1 d
    let parts := I.val.bind fun r ↦ Multiset.replicate (f r / r) r
    obtain ⟨hfsum, hfsupp⟩ := Finset.mem_finsuppAntidiag.mp hf
    have hsum : parts.sum = d := by
      change (I.val.bind (fun r ↦ Multiset.replicate (f r / r) r)).sum = d
      rw [Multiset.sum_bind]
      change (∑ r ∈ I, (Multiset.replicate (f r / r) r).sum) = d
      simp only [Multiset.sum_replicate, nsmul_eq_mul]
      exact (Finset.sum_congr rfl fun r hr ↦ Nat.div_mul_cancel (hdvd r hr)).trans hfsum
    let rho := Nat.Partition.ofSums d parts hsum
    refine ⟨rho, Finset.mem_univ _, ?_⟩
    ext r
    change rho.parts.count r * r = f r
    by_cases hr : r ∈ I
    · have hr0 : r ≠ 0 := Nat.ne_zero_of_lt (Finset.mem_Icc.mp hr).1
      change (Nat.Partition.ofSums d parts hsum).parts.count r * r = f r
      rw [Nat.Partition.count_ofSums_of_ne_zero hsum hr0, Multiset.count_bind]
      change (∑ a ∈ I, (Multiset.replicate (f a / a) a).count r) * r = f r
      simp only [Multiset.count_replicate, Finset.sum_ite_eq', hr, ite_true]
      exact Nat.div_mul_cancel (hdvd r hr)
    · have hz : f r = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hr (hfsupp h)
      rw [hz]
      by_cases hr0 : r = 0
      · simp [hr0]
      · change (Nat.Partition.ofSums d parts hsum).parts.count r * r = 0
        rw [Nat.Partition.count_ofSums_of_ne_zero hsum hr0, Multiset.count_bind]
        change (∑ a ∈ I, (Multiset.replicate (f a / a) a).count r) * r = 0
        simp [Multiset.count_replicate, Finset.sum_ite_eq', hr]

/-- The coefficient of the formal exponential is a sum over partitions of its degree. -/
theorem coeff_seriesExp_eq_sum_partition {A : Type*} [CommRing A] [Algebra ℚ A]
    (f : PowerSeries A) (hf : PowerSeries.constantCoeff f = 0) (d : ℕ) :
    PowerSeries.coeff d (seriesExp f) = ∑ rho : d.Partition,
      ∏ r ∈ Finset.Icc 1 d, (PowerSeries.coeff r f) ^ rho.parts.count r *
        algebraMap ℚ A (1 / ((rho.parts.count r).factorial : ℚ)) := by
  classical
  let I := Finset.Icc 1 d
  let g := ∑ r ∈ I, PowerSeries.monomial r (PowerSeries.coeff r f)
  have hmon (r : ℕ) (hr : r ∈ I) : PowerSeries.constantCoeff
      (PowerSeries.monomial r (PowerSeries.coeff r f)) = 0 :=
    by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_monomial,
      ite_eq_right (Nat.ne_zero_of_lt (Finset.mem_Icc.mp hr).1).symm]
  have hg : PowerSeries.constantCoeff g = 0 :=
    (map_sum _ _ _).trans (Finset.sum_eq_zero hmon)
  have hc (k : ℕ) (hk : k ≤ d) : PowerSeries.coeff k f = PowerSeries.coeff k g := by
    by_cases h0 : k = 0
    · subst k
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, hf, hg]
    · have hm : k ∈ I := Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h0, hk⟩
      simp [g, map_sum, PowerSeries.coeff_monomial, Finset.sum_ite_eq, hm]
  rw [coeff_seriesExp_eq_of_coeff_eq hf hg hc]
  change PowerSeries.coeff d (seriesExp (∑ r ∈ I, PowerSeries.monomial r (PowerSeries.coeff r f))) = _
  rw [seriesExp_sum _ _ hmon, PowerSeries.coeff_prod]
  have hfilter : ∑ a ∈ I.finsuppAntidiag d,
        ∏ r ∈ I, PowerSeries.coeff (a r) (seriesExp (PowerSeries.monomial r (PowerSeries.coeff r f))) =
      ∑ a ∈ admissibleDegreeVectors d,
        ∏ r ∈ I, PowerSeries.coeff (a r) (seriesExp (PowerSeries.monomial r (PowerSeries.coeff r f))) := by
    symm
    simp only [admissibleDegreeVectors, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hall : ∀ r ∈ I, r ∣ a r
    · rw [ite_eq_left hall]
    · rw [ite_eq_right hall]
      have hx : ∃ r ∈ I, ¬ r ∣ a r := by
        simpa only [not_forall, not_imp, exists_prop] using hall
      obtain ⟨r, hr, hn⟩ := hx
      symm
      apply Finset.prod_eq_zero hr
      rw [coeff_seriesExp_monomial _ r _ (Nat.ne_zero_of_lt (Finset.mem_Icc.mp hr).1),
        ite_eq_right hn]
  rw [hfilter, ← partition_image_finsuppAntidiag d, Finset.sum_image]
  · refine Finset.sum_congr rfl fun rho _ ↦ Finset.prod_congr rfl fun r hr ↦ ?_
    have hr0 : r ≠ 0 := Nat.ne_zero_of_lt (Finset.mem_Icc.mp hr).1
    have hdvd : r ∣ rho.parts.count r * r := dvd_mul_left _ _
    change PowerSeries.coeff (rho.parts.count r * r)
      (seriesExp (PowerSeries.monomial r (PowerSeries.coeff r f))) = _
    simp [coeff_seriesExp_monomial _ r _ hr0, hdvd, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hr0)]
  · exact (Nat.Partition.toFinsuppAntidiag_injective d).injOn

end QtSelection.Macdonald
