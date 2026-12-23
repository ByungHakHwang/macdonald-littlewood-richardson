import QtSelection.Diagram
import QtSelection.LR.Schur
import PartitionDivision.TauCeti.Combinatorics.Young.Interlacing

/-!
# The classical horizontal Pieri rule

An LR tableau of one-row content has only the letter zero. Column strictness
then says that the skew shape is a horizontal strip. When the cardinality
has the required value, the zero filling is the unique tableau.
-/

namespace QtSelection.LR

open YoungDiagram TauCeti

/-- The one-row diagram with `m` cells, including the empty diagram at zero. -/
def rowShape (m : ℕ) : YoungDiagram := YoungDiagram.ofPartition (Nat.Partition.indiscrete m)

@[simp] theorem rowShape_card (m : ℕ) : (rowShape m).card = m :=
  YoungDiagram.card_ofPartition _

theorem rowShape_rowLen (m i : ℕ) : (rowShape m).rowLen i = if i = 0 then m else 0 := by
  rw [rowShape, YoungDiagram.rowLen_ofPartition]
  by_cases hm : m = 0
  · subst m
    simp
  · rw [Nat.Partition.indiscrete_parts hm]
    cases i <;> simp

theorem rowShape_colLen (m j : ℕ) : (rowShape m).colLen j = if j < m then 1 else 0 := by
  have hAbove : ¬ (1, j) ∈ rowShape m := by simp [YoungDiagram.mem_iff_lt_rowLen, rowShape_rowLen]
  have hBound : (rowShape m).colLen j ≤ 1 :=
    Nat.le_of_not_gt (fun h => hAbove (YoungDiagram.mem_iff_lt_colLen.mpr h))
  by_cases hj : j < m
  · rw [ite_eq_left hj]
    have hBase : (0, j) ∈ rowShape m := by
      simpa [YoungDiagram.mem_iff_lt_rowLen, rowShape_rowLen] using hj
    have hPos := YoungDiagram.mem_iff_lt_colLen.mp hBase
    omega
  · rw [ite_eq_right hj]
    exact Nat.eq_zero_of_not_pos fun h => hj (by
      simpa [YoungDiagram.mem_iff_lt_rowLen, rowShape_rowLen] using
        (YoungDiagram.mem_iff_lt_colLen.mpr h : (0, j) ∈ rowShape m))

/-- The skew shape `ν / lam` has at most one cell in each column. -/
def HorizontalStrip (lam ν : YoungDiagram) : Prop :=
  lam ≤ ν ∧ ∀ j, ν.colLen j ≤ lam.colLen j + 1

theorem horizontalStrip_iff_interlacedBy {lam ν : YoungDiagram} :
    HorizontalStrip lam ν ↔ ν.InterlacedBy lam := by
  constructor
  · rintro ⟨hle, hcols⟩
    apply YoungDiagram.interlacedBy_iff.mpr
    intro i
    refine ⟨?_, QtSelection.rowLen_mono hle i⟩
    by_contra! hrow
    let j := lam.rowLen i
    have hOut : i + 1 < ν.colLen j :=
      YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hrow)
    have hLeft : lam.colLen j ≤ i := by
      by_contra! hi
      exact Nat.lt_irrefl j
        (YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi))
    have hCol := hcols j
    omega
  · intro h
    refine ⟨h.le, fun j => ?_⟩
    by_contra! hcol
    have hin : (lam.colLen j, j) ∈ lam :=
      h.mem_of_lt (Nat.lt_succ_self _) (YoungDiagram.mem_iff_lt_colLen.mpr hcol)
    exact Nat.lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp hin)

private theorem zero_entry {lam ν : YoungDiagram} {m : ℕ}
    (T : LRTableau lam ν (rowShape m)) (i j : ℕ) : T.val i j = 0 := by
  by_cases hc : (i, j) ∈ ν.cells \ lam.cells
  · by_contra hn
    have hContent : 0 < T.val.content (T.val i j) := by
      rw [SkewSemistandardYoungTableau.content_apply]
      exact Finset.card_pos.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨hc, rfl⟩⟩
    rw [congrFun T.property.1 _, rowShape_rowLen, ite_eq_right hn] at hContent
    exact (Nat.lt_irrefl _ hContent)
  · exact T.val.zeros_of_notMem_sdiff hc

private theorem horizontalStrip_of_tableau {lam ν : YoungDiagram} {m : ℕ}
    (T : LRTableau lam ν (rowShape m)) : HorizontalStrip lam ν := by
  refine ⟨T.val.le, fun j => ?_⟩
  by_contra! hcol
  have hAbove : (lam.colLen j, j) ∉ lam := by
    rw [YoungDiagram.mem_iff_lt_colLen]
    exact lt_irrefl _
  have hBelow : (lam.colLen j + 1, j) ∈ ν := YoungDiagram.mem_iff_lt_colLen.mpr hcol
  have hStrict := T.val.col_strict (Nat.lt_succ_self _) hAbove hBelow
  rw [zero_entry T, zero_entry T] at hStrict
  exact (Nat.lt_irrefl _ hStrict)

private def zeroTableau {lam ν : YoungDiagram} (h : HorizontalStrip lam ν) :
    SkewSemistandardYoungTableau lam ν where
  entry := fun _ _ => 0
  le := h.1
  row_weak' := fun _ _ _ => le_rfl
  col_strict' := fun hrow habove hbelow =>
    (habove ((horizontalStrip_iff_interlacedBy.mp h).mem_of_lt hrow hbelow)).elim
  zeros_inner' := fun _ => rfl
  zeros' := fun _ => rfl

private theorem zeroTableau_content {lam ν : YoungDiagram} {m : ℕ}
    (hStrip : HorizontalStrip lam ν) (hSize : ν.card = lam.card + m) :
    ⇑(zeroTableau hStrip).content = (rowShape m).rowLen := by
  funext k
  rw [SkewSemistandardYoungTableau.content_apply, rowShape_rowLen]
  change ((ν.cells \ lam.cells).filter fun _ => 0 = k).card = _
  by_cases hk : k = 0
  · subst k
    simp only [Finset.filter_true, ite_true]
    rw [Finset.card_sdiff_of_subset (cells_subset_iff.mpr hStrip.1)]
    change ν.card - lam.card = m
    omega
  · simp [hk, Ne.symm hk]

private def tableauOfHorizontalStrip {lam ν : YoungDiagram} {m : ℕ}
    (hStrip : HorizontalStrip lam ν) (hSize : ν.card = lam.card + m) :
    LRTableau lam ν (rowShape m) :=
  ⟨zeroTableau hStrip, zeroTableau_content hStrip hSize, by
    intro p hp k
    have hCount := hp.count_le (k + 1)
    rw [SkewSemistandardYoungTableau.count_readingWord,
      congrFun (zeroTableau_content hStrip hSize) _, rowShape_rowLen,
      ite_eq_right (Nat.succ_ne_zero k)] at hCount
    exact (Nat.eq_zero_of_le_zero hCount).le.trans (Nat.zero_le _)⟩

/-- The coefficient of a one-row product is the indicator of a horizontal
strip of the prescribed size. -/
theorem coefficient_rowShape_eq_ite (m : ℕ) (lam ν : YoungDiagram) :
    open scoped Classical in
    coefficient lam (rowShape m) ν =
      if HorizontalStrip lam ν ∧ ν.card = lam.card + m then 1 else 0 := by
  classical
  by_cases h : HorizontalStrip lam ν ∧ ν.card = lam.card + m
  · rw [ite_eq_left h, coefficient]
    let : Unique (LRTableau lam ν (rowShape m)) :=
      ⟨⟨tableauOfHorizontalStrip h.1 h.2⟩, fun T =>
        Subtype.ext (SkewSemistandardYoungTableau.ext fun i j => zero_entry T i j)⟩
    exact Nat.card_unique
  · rw [ite_eq_right h, coefficient]
    let : IsEmpty (LRTableau lam ν (rowShape m)) :=
      ⟨fun T => h ⟨horizontalStrip_of_tableau T, by simpa using T.card_eq⟩⟩
    exact Nat.card_of_isEmpty

theorem coefficient_rowShape_eq_one_iff (m : ℕ) (lam ν : YoungDiagram) :
    coefficient lam (rowShape m) ν = 1 ↔ HorizontalStrip lam ν ∧ ν.card = lam.card + m := by
  classical
  by_cases h : HorizontalStrip lam ν ∧ ν.card = lam.card + m
  · simp [coefficient_rowShape_eq_ite, h]
  · simp [coefficient_rowShape_eq_ite, h]

theorem coefficient_rowShape_eq_zero_iff (m : ℕ) (lam ν : YoungDiagram) :
    coefficient lam (rowShape m) ν = 0 ↔ ¬ (HorizontalStrip lam ν ∧ ν.card = lam.card + m) := by
  classical
  by_cases h : HorizontalStrip lam ν ∧ ν.card = lam.card + m
  · simp [coefficient_rowShape_eq_ite, h]
  · simp [coefficient_rowShape_eq_ite, h]

/-- A horizontal strip of size `m` occupies `m` distinct columns, so the
one-row content diagram is contained in the output. -/
theorem rowShape_le_of_horizontalStrip {lam ν : YoungDiagram} {m : ℕ}
    (hStrip : HorizontalStrip lam ν) (hSize : ν.card = lam.card + m) : rowShape m ≤ ν := by
  have hCard : (ν.cells \ lam.cells).card = m := by
    rw [Finset.card_sdiff_of_subset (cells_subset_iff.mpr hStrip.1)]
    change ν.card - lam.card = m
    omega
  have hWidth : (ν.cells \ lam.cells).card ≤ ν.rowLen 0 := by
    rw [← Finset.card_range (ν.rowLen 0)]
    apply Finset.card_le_card_of_injOn (Prod.snd : ℕ × ℕ → ℕ)
    · rintro ⟨i, j⟩ h
      have hc : (i, j) ∈ ν := (Finset.mem_sdiff.mp h).1
      exact Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_rowLen.mp
        (ν.up_left_mem (Nat.zero_le i) le_rfl hc))
    · rintro ⟨i, j⟩ hi ⟨k, l⟩ hk he
      change j = l at he
      subst l
      have hint := horizontalStrip_iff_interlacedBy.mp hStrip
      rcases lt_trichotomy i k with hil | heq | hkl
      · exact ((Finset.mem_sdiff.mp hi).2
          (hint.mem_of_lt hil (Finset.mem_sdiff.mp hk).1)).elim
      · exact Prod.ext heq rfl
      · exact ((Finset.mem_sdiff.mp hk).2
          (hint.mem_of_lt hkl (Finset.mem_sdiff.mp hi).1)).elim
  rw [hCard] at hWidth
  apply YoungDiagram.le_of_forall_rowLen_le
  intro i
  rw [rowShape_rowLen]
  split_ifs with hi
  · simpa only [hi] using hWidth
  · exact Nat.zero_le _

/-- Stretching a one-row diagram multiplies the row length. -/
@[simp] theorem stretch_rowShape (n m : ℕ) :
    QtSelection.stretch n (rowShape m) = rowShape (n * m) := by
  apply YoungDiagram.rowLen_injective
  funext i
  rw [QtSelection.rowLen_stretch, rowShape_rowLen, rowShape_rowLen]
  split_ifs <;> simp

/-- Horizontal stretching preserves the horizontal-strip condition. -/
theorem HorizontalStrip.stretch {lam ν : YoungDiagram} (h : HorizontalStrip lam ν) (n : ℕ) :
    HorizontalStrip (QtSelection.stretch n lam) (QtSelection.stretch n ν) := by
  apply horizontalStrip_iff_interlacedBy.mpr
  apply YoungDiagram.interlacedBy_iff.mpr
  have hRows := YoungDiagram.interlacedBy_iff.mp (horizontalStrip_iff_interlacedBy.mp h)
  intro i
  simp only [QtSelection.rowLen_stretch]
  exact ⟨Nat.mul_le_mul_left _ (hRows i).1, Nat.mul_le_mul_left _ (hRows i).2⟩

end QtSelection.LR
