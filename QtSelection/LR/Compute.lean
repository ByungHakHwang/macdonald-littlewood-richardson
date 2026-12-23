import QtSelection.LR.Schur
import Mathlib.Data.Fintype.Pi

/-!
# Computing Littlewood–Richardson coefficients

Enumerate assignments to the cells of the skew shape. The alphabet is the
set of rows of the content diagram, and an entry in row `i` is at most `i`.
Each test uses finite quantifiers.
-/

namespace QtSelection.LR

open TauCeti YoungDiagram

private abbrev SkewCell (inner outer : YoungDiagram) :=
  ↥(outer.cells \ inner.cells)

private abbrev Filling (inner outer μ : YoungDiagram) :=
  (c : SkewCell inner outer) → Fin (min (μ.colLen 0) (c.val.1 + 1))

private theorem mem_skew {inner outer : YoungDiagram} (c : ℕ × ℕ) :
    c ∈ outer.cells \ inner.cells ↔ c ∈ outer ∧ c ∉ inner := by
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells]

private def entry {inner outer μ : YoungDiagram} (w : Filling inner outer μ)
    (i j : ℕ) : ℕ :=
  if h : (i, j) ∈ outer.cells \ inner.cells then w ⟨(i, j), h⟩ else 0

private theorem entry_of_skew {inner outer μ : YoungDiagram} (w : Filling inner outer μ)
    (c : SkewCell inner outer) : entry w c.val.1 c.val.2 = w c := by
  rcases c with ⟨⟨i, j⟩, h⟩
  exact dite_eq_left h

private def RowsWeak {inner outer μ : YoungDiagram} (w : Filling inner outer μ) : Prop :=
  ∀ c d, c.val.1 = d.val.1 → c.val.2 < d.val.2 → (w c : ℕ) ≤ w d

private instance {inner outer μ : YoungDiagram} (w : Filling inner outer μ) :
    Decidable (RowsWeak w) := by unfold RowsWeak; infer_instance

private def ColumnsStrict {inner outer μ : YoungDiagram} (w : Filling inner outer μ) : Prop :=
  ∀ c d, c.val.2 = d.val.2 → c.val.1 < d.val.1 → (w c : ℕ) < w d

private instance {inner outer μ : YoungDiagram} (w : Filling inner outer μ) :
    Decidable (ColumnsStrict w) := by unfold ColumnsStrict; infer_instance

private def contentCount {inner outer μ : YoungDiagram} (w : Filling inner outer μ)
    (k : ℕ) : ℕ :=
  ((outer.cells \ inner.cells).filter fun c => entry w c.1 c.2 = k).card

private def ContentMatches {inner outer μ : YoungDiagram} (w : Filling inner outer μ) : Prop :=
  ∀ k : Fin (μ.colLen 0), contentCount w k = μ.rowLen k

private instance {inner outer μ : YoungDiagram} (w : Filling inner outer μ) :
    Decidable (ContentMatches w) := by unfold ContentMatches; infer_instance

private theorem contentMatches_iff {inner outer μ : YoungDiagram} (w : Filling inner outer μ) :
    ContentMatches w ↔ ∀ k : ℕ, contentCount w k = μ.rowLen k := by
  refine ⟨fun hw k => ?_, fun hw k => hw k⟩
  by_cases h : k < μ.colLen 0
  · exact hw ⟨k, h⟩
  · rw [rowLen_eq_zero_iff.mpr (le_of_not_gt h), contentCount, Finset.card_eq_zero]
    apply Finset.filter_eq_empty_iff.mpr
    intro c hc he
    have hEntry := entry_of_skew w ⟨c, hc⟩
    exact h (he ▸ hEntry ▸ (w ⟨c, hc⟩).isLt.trans_le (min_le_left _ _))

private def readingWord {inner outer μ : YoungDiagram} (w : Filling inner outer μ) : List ℕ :=
  (List.range (outer.colLen 0)).flatMap fun i =>
    ((List.range' (inner.rowLen i) (outer.rowLen i - inner.rowLen i)).map (entry w i)).reverse

private theorem readingWord_entries_lt {inner outer μ : YoungDiagram} (w : Filling inner outer μ)
    {k : ℕ} (hk : k ∈ readingWord w) : k < μ.colLen 0 := by
  simp only [readingWord, List.mem_flatMap, List.mem_range, List.mem_reverse,
    List.mem_map, List.mem_range'_1] at hk
  obtain ⟨i, _, j, hj, rfl⟩ := hk
  have hc : (i, j) ∈ outer.cells \ inner.cells := (mem_skew (i, j)).mpr <| by
    simp only [mem_iff_lt_rowLen]
    omega
  rw [entry_of_skew w ⟨(i, j), hc⟩]
  exact (w ⟨(i, j), hc⟩).isLt.trans_le (min_le_left _ _)

private def LatticePrefixes {inner outer μ : YoungDiagram} (w : Filling inner outer μ) : Prop :=
  ∀ (n : Fin ((readingWord w).length + 1)) (k : Fin (μ.colLen 0)),
    ((readingWord w).take n).count (k.val + 1) ≤ ((readingWord w).take n).count k.val

private instance {inner outer μ : YoungDiagram} (w : Filling inner outer μ) :
    Decidable (LatticePrefixes w) := by unfold LatticePrefixes; infer_instance

private theorem latticePrefixes_iff {inner outer μ : YoungDiagram} (w : Filling inner outer μ) :
    LatticePrefixes w ↔ (readingWord w).IsLatticeWord := by
  constructor
  · intro h p hp k
    by_cases hk : k < μ.colLen 0
    · have hn : p.length < (readingWord w).length + 1 := Nat.lt_succ_of_le hp.length_le
      simpa only [← List.prefix_iff_eq_take.mp hp] using h ⟨p.length, hn⟩ ⟨k, hk⟩
    · rw [List.count_eq_zero_of_not_mem]
      · exact Nat.zero_le _
      · intro hm
        have hlt := readingWord_entries_lt w (hp.subset hm)
        omega
  · intro h n k
    exact h _ (List.take_prefix n.val _) k

private def ValidFilling {inner outer μ : YoungDiagram} (w : Filling inner outer μ) : Prop :=
  RowsWeak w ∧ ColumnsStrict w ∧ ContentMatches w ∧ LatticePrefixes w

private instance {inner outer μ : YoungDiagram} (w : Filling inner outer μ) :
    Decidable (ValidFilling w) := by unfold ValidFilling; infer_instance

private def skewTableauOfFilling {inner outer μ : YoungDiagram} (h : inner ≤ outer)
    (w : Filling inner outer μ) (hRow : RowsWeak w) (hCol : ColumnsStrict w) :
    SkewSemistandardYoungTableau inner outer where
  entry := entry w
  le := h
  row_weak' := by
    intro i j k hjk hnotin houter
    let c : SkewCell inner outer := ⟨(i, j), (mem_skew _).mpr
      ⟨outer.up_left_mem le_rfl hjk.le houter, hnotin⟩⟩
    let d : SkewCell inner outer := ⟨(i, k), (mem_skew _).mpr
      ⟨houter, fun hk => hnotin (inner.up_left_mem le_rfl hjk.le hk)⟩⟩
    have hcd := hRow c d rfl hjk
    change entry w c.val.1 c.val.2 ≤ entry w d.val.1 d.val.2
    simpa only [entry_of_skew] using hcd
  col_strict' := by
    intro i k j hik hnotin houter
    let c : SkewCell inner outer := ⟨(i, j), (mem_skew _).mpr
      ⟨outer.up_left_mem hik.le le_rfl houter, hnotin⟩⟩
    let d : SkewCell inner outer := ⟨(k, j), (mem_skew _).mpr
      ⟨houter, fun hk => hnotin (inner.up_left_mem hik.le le_rfl hk)⟩⟩
    have hcd := hCol c d rfl hik
    change entry w c.val.1 c.val.2 < entry w d.val.1 d.val.2
    simpa only [entry_of_skew] using hcd
  zeros_inner' := by
    intro i j hinner
    unfold entry
    exact dite_eq_right (fun hc => ((mem_skew (i, j)).mp hc).2 hinner)
  zeros' := by
    intro i j houter
    unfold entry
    exact dite_eq_right (fun hc => houter ((mem_skew (i, j)).mp hc).1)

private def fillingOfTableau {inner outer μ : YoungDiagram}
    (T : LRTableau inner outer μ) : Filling inner outer μ :=
  fun c => ⟨T.val c.val.1 c.val.2, lt_min (T.val.apply_lt_colLen_zero_of_content_le
    (fun k => (congrFun T.property.1 k).le)
    (le_of_not_gt (fun hk => ((mem_skew c.val).mp c.property).2 (mem_iff_lt_rowLen.mpr hk)))
    (mem_iff_lt_rowLen.mp ((mem_skew c.val).mp c.property).1))
    (Nat.lt_succ_of_le (LRTableau.entry_le T _ _))⟩

private theorem entry_fillingOfTableau {inner outer μ : YoungDiagram}
    (T : LRTableau inner outer μ) (i j : ℕ) : entry (fillingOfTableau T) i j = T.val i j := by
  by_cases hc : (i, j) ∈ outer.cells \ inner.cells
  · exact entry_of_skew (fillingOfTableau T) ⟨(i, j), hc⟩
  · exact (dite_eq_right hc).trans (T.val.zeros_of_notMem_sdiff hc).symm

private def validFillingEquiv {inner outer μ : YoungDiagram} (h : inner ≤ outer) :
    {w : Filling inner outer μ // ValidFilling w} ≃ LRTableau inner outer μ where
  toFun w :=
    ⟨skewTableauOfFilling h w.val w.property.1 w.property.2.1,
      funext fun k => ((SkewSemistandardYoungTableau.content_apply _ k).trans
        ((contentMatches_iff w.val).mp w.property.2.2.1 k)),
      (latticePrefixes_iff w.val).mp w.property.2.2.2⟩
  invFun T := ⟨fillingOfTableau T, by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c d hrow hcol
      change T.val c.val.1 c.val.2 ≤ T.val d.val.1 d.val.2
      rw [hrow]
      exact T.val.row_weak hcol ((mem_skew d.val).mp d.property).1
    · intro c d hcol hrow
      change T.val c.val.1 c.val.2 < T.val d.val.1 d.val.2
      rw [hcol]
      exact T.val.col_strict hrow (by
        rw [← hcol]
        exact ((mem_skew c.val).mp c.property).2) ((mem_skew d.val).mp d.property).1
    · apply (contentMatches_iff _).mpr
      intro k
      rw [contentCount]
      simp only [entry_fillingOfTableau, ← SkewSemistandardYoungTableau.content_apply]
      exact congrFun T.property.1 k
    · apply (latticePrefixes_iff _).mpr
      have hEntry : entry (fillingOfTableau T) = ⇑T.val :=
        funext fun i => funext fun j => entry_fillingOfTableau T i j
      have hRows : (fun i =>
        ((List.range' (inner.rowLen i) (outer.rowLen i - inner.rowLen i)).map
          (T.val i)).reverse) = T.val.rowReadingWord :=
        funext fun i => (T.val.rowReadingWord_def i).symm
      unfold readingWord
      rw [hEntry, hRows, ← T.val.readingWord_def]
      exact T.property.2⟩
  left_inv w := by
    apply Subtype.ext
    funext c
    apply Fin.ext
    exact entry_of_skew w.val c
  right_inv T := by
    exact Subtype.ext (SkewSemistandardYoungTableau.ext (entry_fillingOfTableau T))

/-- Count skew tableaux by testing all fillings of the skew shape with row-bounded entries. -/
def computeCoefficient (lam μ ν : YoungDiagram) : ℕ :=
  if lam.cells ⊆ ν.cells then
    ((Finset.univ : Finset (Filling lam ν μ)).filter ValidFilling).card
  else 0

theorem computeCoefficient_eq (lam μ ν : YoungDiagram) :
    computeCoefficient lam μ ν = coefficient lam μ ν := by
  unfold computeCoefficient coefficient
  split_ifs with h
  · rw [← Nat.card_congr (validFillingEquiv (μ := μ) (cells_subset_iff.mp h)),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  · exact (coefficient_eq_zero_of_not_le fun hle => h (cells_subset_iff.mpr hle)).symm

end QtSelection.LR
