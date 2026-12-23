module

public import PartitionDivision.Macdonald.PrincipalSpecialization
public import PartitionDivision.Macdonald.SchurPrincipal
public import QtSelection.Diagram
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# A telescoping identity for the principal specialization

Within a row, cells of constant leg occupy consecutive arm intervals.
The ratio of the row's numerator product to these interval products is
the product of the row-pair factors in the principal specialization.
-/

@[expose] public section

namespace QtSelection.Macdonald

open Nat.PartitionVector.Macdonald

variable {K : Type*} [Field K]

private theorem product_segment_ratios_mul_row_pairs
    (U : ℕ → ℕ → K) (cuts : ℕ → ℕ) (n : ℕ)
    (hu : ∀ b d, 0 < b → U b d ≠ 0) (hzero : U 1 (cuts 0) = 1)
    (hn : 0 < n) :
    (∏ r ∈ Finset.range n, U (r + 1) (cuts (r + 1)) / U (r + 1) (cuts r)) *
      (∏ j ∈ Finset.Ico 1 n, U (j + 1) (cuts j) / U j (cuts j)) = U n (cuts n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction m with
  | zero =>
    simp [hzero]
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le m))]
    calc
      _ = ((∏ r ∈ Finset.range (m + 1), U (r + 1) (cuts (r + 1)) / U (r + 1) (cuts r)) *
          (∏ j ∈ Finset.Ico 1 (m + 1), U (j + 1) (cuts j) / U j (cuts j))) *
          ((U (m + 1 + 1) (cuts (m + 1 + 1)) / U (m + 1 + 1) (cuts (m + 1))) *
            (U (m + 1 + 1) (cuts (m + 1)) / U (m + 1) (cuts (m + 1)))) := by ring
      _ = _ := by
        rw [ih (Nat.succ_pos _)]
        field_simp [hu _ _ (Nat.succ_pos _)]

private theorem pochhammer_ne_zero (q t : K) (b d : ℕ)
    (hbinom : ∀ a b, 0 < b → specializationBinomial q t a b ≠ 0) (hb : 0 < b) :
    specializationPochhammer q t b d ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun a _ ↦ hbinom a b hb

private theorem prod_arm_interval_eq_pochhammer_div (q t : K)
    (b left right : ℕ) (h : left ≤ right)
    (hnz : specializationPochhammer q t b left ≠ 0) :
    (∏ a ∈ Finset.Ico left right, specializationBinomial q t a b) =
      specializationPochhammer q t b right / specializationPochhammer q t b left := by
  apply (eq_div_iff_mul_eq hnz).mpr
  rw [mul_comm, specializationPochhammer, Finset.prod_range_mul_prod_Ico _ h]
  rfl

/-- Converting the product over constant-leg arm intervals to the
row-pair quotient. The cuts start at zero and end at the row length. -/
theorem principalRowQuotient_eq_product_rowPairs (q t : K) (cuts : ℕ → ℕ) (n : ℕ)
    (hcuts : Monotone cuts) (hzero : cuts 0 = 0) (hn : 0 < n)
    (hbinom : ∀ a b, 0 < b → specializationBinomial q t a b ≠ 0) :
    specializationPochhammer q t n (cuts n) /
      (∏ r ∈ Finset.range n, ∏ a ∈ Finset.Ico (cuts r) (cuts (r + 1)),
        specializationBinomial q t a (r + 1)) =
      ∏ j ∈ Finset.Ico 1 n, specializationPochhammer q t (j + 1) (cuts j) /
        specializationPochhammer q t j (cuts j) := by
  have hu (b d : ℕ) (hb : 0 < b) : specializationPochhammer q t b d ≠ 0 :=
    pochhammer_ne_zero q t b d hbinom hb
  have hsegment :
      (∏ r ∈ Finset.range n, ∏ a ∈ Finset.Ico (cuts r) (cuts (r + 1)),
        specializationBinomial q t a (r + 1)) =
      ∏ r ∈ Finset.range n, specializationPochhammer q t (r + 1) (cuts (r + 1)) /
        specializationPochhammer q t (r + 1) (cuts r) := by
    apply Finset.prod_congr rfl
    intro r _
    exact prod_arm_interval_eq_pochhammer_div q t _ _ _ (hcuts (Nat.le_succ r))
      (hu _ _ (Nat.succ_pos r))
  rw [hsegment]
  have hden : (∏ r ∈ Finset.range n, specializationPochhammer q t (r + 1) (cuts (r + 1)) /
      specializationPochhammer q t (r + 1) (cuts r)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ ↦
      div_ne_zero (hu _ _ (Nat.succ_pos r)) (hu _ _ (Nat.succ_pos r))
  apply (div_eq_iff hden).mpr
  rw [mul_comm]
  exact (product_segment_ratios_mul_row_pairs (specializationPochhammer q t) cuts n hu
    (by simp [specializationPochhammer, hzero]) hn).symm

private theorem prod_segmented_Ico (cuts : ℕ → ℕ) (hcuts : Monotone cuts)
    (n : ℕ) (f : ℕ → K) :
    (∏ r ∈ Finset.range n, ∏ a ∈ Finset.Ico (cuts r) (cuts (r + 1)), f a) =
      ∏ a ∈ Finset.Ico (cuts 0) (cuts n), f a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih,
      Finset.prod_Ico_consecutive f (hcuts (Nat.zero_le n)) (hcuts (Nat.le_succ n))]

private theorem leg_of_arm_interval (mu : YoungDiagram) (i r a : ℕ)
    (ha : mu.rowLen i - mu.rowLen (i + r) ≤ a)
    (ha' : a < mu.rowLen i - mu.rowLen (i + r + 1)) :
    leg mu (i, mu.rowLen i - (a + 1)) = r := by
  let j := mu.rowLen i - (a + 1)
  have hrow := mu.rowLen_anti i (i + r) (Nat.le_add_right i r)
  have htop : j < mu.rowLen (i + r) := by dsimp [j]; omega
  have hbot : mu.rowLen (i + r + 1) ≤ j := by dsimp [j]; omega
  have hbelow : i + r < mu.colLen j :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr htop)
  have habove : mu.colLen j ≤ i + r + 1 := by
    apply Nat.le_of_not_gt
    intro h
    exact (Nat.not_lt_of_ge hbot)
      (YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h))
  change mu.colLen j - (i + 1) = r
  omega

/-- The principal specialization quotient of a row, with the denominator
written as the product of its actual lower hook factors. -/
theorem principalRowHookQuotient_eq_product_rowPairs (q t : K)
    (mu : YoungDiagram) (N i : ℕ) (hN : mu.colLen 0 ≤ N) (hi : i < N)
    (hbinom : ∀ a b, 0 < b → specializationBinomial q t a b ≠ 0) :
    specializationPochhammer q t (N - i) (mu.rowLen i) /
      (∏ j ∈ Finset.range (mu.rowLen i),
        specializationBinomial q t (arm mu (i, j)) (leg mu (i, j) + 1)) =
      ∏ r ∈ Finset.Ico 1 (N - i),
        specializationPochhammer q t (r + 1) (mu.rowLen i - mu.rowLen (i + r)) /
          specializationPochhammer q t r (mu.rowLen i - mu.rowLen (i + r)) := by
  let n := N - i
  let w := mu.rowLen i
  let cuts := fun r ↦ w - mu.rowLen (i + r)
  have hcuts : Monotone cuts := fun _ _ hab ↦ Nat.sub_le_sub_left
    (mu.rowLen_anti _ _ (Nat.add_le_add_left hab i)) _
  have hzero : cuts 0 = 0 := by simp [cuts, w]
  have hend : cuts n = w := by
    have hN' : mu.colLen 0 ≤ i + n := by dsimp [n]; omega
    simp [cuts, rowLen_eq_zero_of_height mu hN']
  have hn : 0 < n := Nat.sub_pos_of_lt hi
  let factor := fun a ↦ specializationBinomial q t a (leg mu (i, w - (a + 1)) + 1)
  have hden :
      (∏ r ∈ Finset.range n, ∏ a ∈ Finset.Ico (cuts r) (cuts (r + 1)),
        specializationBinomial q t a (r + 1)) =
      ∏ j ∈ Finset.range w, specializationBinomial q t (arm mu (i, j)) (leg mu (i, j) + 1) := by
    calc
      _ = ∏ r ∈ Finset.range n, ∏ a ∈ Finset.Ico (cuts r) (cuts (r + 1)), factor a := by
        apply Finset.prod_congr rfl
        intro r _
        apply Finset.prod_congr rfl
        intro a ha
        have hl := leg_of_arm_interval mu i r a (Finset.mem_Ico.mp ha).1
          (by simpa only [cuts, Nat.add_assoc] using (Finset.mem_Ico.mp ha).2)
        simp [factor, w, hl]
      _ = ∏ a ∈ Finset.range w, factor a := by
        rw [prod_segmented_Ico cuts hcuts, hzero, hend, Nat.Ico_zero_eq_range]
      _ = _ := by
        rw [← Finset.prod_range_reflect factor w]
        apply Finset.prod_congr rfl
        intro j hj
        have hj' : j < w := Finset.mem_range.mp hj
        have harm : w - 1 - j = arm mu (i, j) := by dsimp [w, arm]; omega
        have hcol : w - (w - 1 - j + 1) = j := by omega
        dsimp [factor]
        rw [hcol, harm]
  change specializationPochhammer q t n w / _ = _
  rw [← hden, ← hend]
  exact principalRowQuotient_eq_product_rowPairs q t cuts n hcuts hzero hn hbinom

open PartitionDivision.Macdonald
open Nat.PartitionVector.Pieri (rowDistance rowDifference)

/-- The row-pair form of the principal specialization is the product of
cell numerator and lower hook denominator factors, row by row. -/
theorem principalSpecialization_eq_product_hook_rows (q t : K) {N : ℕ}
    (lam : Nat.PartitionVector N)
    (hbinom : ∀ a b, 0 < b → specializationBinomial q t a b ≠ 0) :
    principalSpecialization q t lam =
      t ^ nStatistic lam *
        ∏ i : Fin N, (specializationPochhammer q t (N - i.val) (lam i) /
          ∏ j ∈ Finset.range (lam i), specializationBinomial q t
            (arm (youngDiagram lam) (i.val, j)) (leg (youngDiagram lam) (i.val, j) + 1)) := by
  rw [principalSpecialization]
  congr 1
  simp only [orderedRowPairs, Finset.prod_filter, Finset.prod_product]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_filter]
  have hrow := principalRowHookQuotient_eq_product_rowPairs q t (youngDiagram lam) N i.val
    (colLen_zero_youngDiagram_le lam) i.isLt hbinom
  rw [rowLen_youngDiagram lam i] at hrow
  rw [hrow]
  apply Finset.prod_bij (fun j _ ↦ j.val - i.val)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_Ico]
    omega
  · intro j hj k hk heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
    apply Fin.ext
    omega
  · intro r hr
    obtain ⟨hpos, hrange⟩ := Finset.mem_Ico.mp hr
    have hjN : i.val + r < N := by omega
    refine ⟨⟨i.val + r, hjN⟩, ?_, ?_⟩
    · have hj : i.val < i.val + r := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    · simp
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hshift : i.val + (j.val - i.val) = j.val := by omega
    simp only [principalRowFactor, rowDistance, rowDifference, hshift, rowLen_youngDiagram]

end QtSelection.Macdonald
