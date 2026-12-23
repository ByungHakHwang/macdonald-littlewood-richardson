import QtSelection.ContentRule.Readings
import QtSelection.ContentRule.Pieces

/-!
# The dual tableau

The dual of a tableau with boundary `(λ, μ, ν)` is a tableau with boundary `(μ', λ', ν')`. It is
computed as follows. Write one into the cell in row `i` and column `j` of `ν` if column `j` of the
tableau contains the entry `i`, and zero otherwise. Transpose this array and exchange zeros and
ones. For each column, write the row indices of the ones of the new array in increasing order into
the lowest cells, and write zeros into the other cells.

We prove that the result is a tableau and has the stated boundary. An entry of the dual in the
column that belongs to row `i` of `ν` is at most `v` if and only if its row index is less than `v`
plus the number of entries `i` in the columns of the tableau from `v` on, where rows and columns are
counted from zero. So the conditions on the dual follow from two properties of the array.
-/

namespace QtSelection.ContentRule.Filling

open Finset

/-- The number of columns of a filling. -/
def width (t : Filling) : ℕ := (t.row 0).length

/-- Column `j` of the filling contains the entry `k`, where `k` is positive. -/
def InColumn (t : Filling) (j k : ℕ) : Prop := ∃ r ∈ t, r.getD j 0 = k

instance (t : Filling) (j k : ℕ) : Decidable (t.InColumn j k) := by
  unfold InColumn; infer_instance

/-- The column of the dual that belongs to row `i` of the filling. The numbers of the columns of the
filling without the entry `i + 1` are written into the lowest cells. -/
def dualColumn (t : Filling) (i : ℕ) : List ℕ :=
  let ones := (List.range (t.row i).length).filter fun j ↦ ¬ t.InColumn j (i + 1)
  List.replicate ((t.row i).length - ones.length) 0 ++ ones.map (· + 1)

/-- The dual of a tableau. -/
def dual (t : Filling) : Filling :=
  (List.range t.width).map fun j ↦
    (List.range (t.countP fun r ↦ j < r.length)).map fun i ↦ (t.dualColumn i).getD j 0

/-- If a property holds for an element of a list whenever it holds for a later one, then the
elements with this property are the first ones. -/
private theorem lt_countP_iff {α : Type*} {p : α → Prop} [DecidablePred p] {l : List α}
    (h : l.Pairwise fun a b ↦ p b → p a) {i : ℕ} (hi : i < l.length) :
    i < l.countP p ↔ p l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp h
    by_cases hp : p a
    · cases i with
      | zero => simp [hp]
      | succ i => simpa [hp] using ih hl (by simpa using hi)
    · have hn : l.countP p = 0 := List.countP_eq_zero.mpr fun b hb ↦ by
        simpa using fun h ↦ hp (ha b hb h)
      have : ¬ p (a :: l)[i] := by
        cases i with
        | zero => exact hp
        | succ i => exact fun h ↦ hp (ha _ (List.getElem_mem _) h)
      simp [hn, hp, this]

private theorem countP_range (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (List.range n).countP p = #{j ∈ range n | p j} := by
  rw [← Nat.count, Nat.count_eq_card_filter_range]

variable {t : Filling}

private theorem countP_row_eq_card (t : Filling) (r : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (t.row r).countP P = #{j ∈ range (t.row r).length | P (t.entry (r, j))} := by
  have h : t.row r = (List.range (t.row r).length).map fun j ↦ t.entry (r, j) :=
    List.ext_getElem (by simp) fun j h _ ↦ by simp [entry, List.getElem?_eq_getElem h]
  conv_lhs => rw [h, List.countP_map]
  exact countP_range _ fun j ↦ P (t.entry (r, j))

/-! ### The entries of a tableau -/

section Entries

private theorem length_anti (ht : t.IsTableau) {r r' : ℕ} (h : r ≤ r') :
    (t.row r').length ≤ (t.row r).length := by
  rw [← ht.rowLen_output, ← ht.rowLen_output]
  exact t.boundary.output.rowLen_anti r r' h

private theorem lt_length_iff (ht : t.IsTableau) {r : ℕ} : r < t.length ↔ 0 < (t.row r).length := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [row, List.getD_eq_getElem _ _ h]
    exact List.length_pos_iff.mpr (ht.row_ne _ (List.getElem_mem h))
  · by_contra hr
    simp [row, List.getElem?_eq_none (not_lt.mp hr)] at h

private theorem pairwise_row (ht : t.IsTableau) (r : ℕ) : (t.row r).Pairwise (· ≤ ·) := by
  by_cases hr : r < t.length
  · rw [row, List.getD_eq_getElem _ _ hr]
    exact ht.row_weak _ (List.getElem_mem hr)
  · simp [row, List.getElem?_eq_none (not_lt.mp hr)]

private theorem entry_eq {r j : ℕ} (hj : j < (t.row r).length) : t.entry (r, j) = (t.row r)[j] := by
  simp [entry, List.getElem?_eq_getElem hj]

private theorem entry_lt_iff (ht : t.IsTableau) {r j v : ℕ} (hj : j < (t.row r).length) :
    t.entry (r, j) < v ↔ j < (t.row r).countP (· < v) := by
  rw [entry_eq hj]
  exact (lt_countP_iff ((pairwise_row ht r).imp fun h h' ↦ lt_of_le_of_lt h h') hj).symm

private theorem entry_mono (ht : t.IsTableau) {r j j' : ℕ} (h : j ≤ j')
    (hj : j' < (t.row r).length) : t.entry (r, j) ≤ t.entry (r, j') := by
  rw [← Nat.lt_succ_iff, entry_lt_iff ht (h.trans_lt hj)]
  exact h.trans_lt ((entry_lt_iff ht hj).mp (Nat.lt_succ_self _))

/-- The entries increase strictly down the columns, except for the zeros. -/
private theorem entry_strict (ht : t.IsTableau) {r r' j k : ℕ} (h : r < r')
    (hj : j < (t.row r').length) (hk : t.entry (r', j) ≤ k + 1) : t.entry (r, j) ≤ k := by
  induction r' with
  | zero => omega
  | succ r' ih =>
    have hj' := hj.trans_le (length_anti ht (Nat.le_succ r'))
    have h' : t.entry (r', j) ≤ k := by
      rw [← Nat.lt_succ_iff, entry_lt_iff ht hj']
      refine lt_of_lt_of_le ?_ (ht.column r' k)
      have := (entry_lt_iff ht hj).mp (Nat.lt_succ_of_le hk)
      simpa only [Nat.lt_succ_iff] using this
    obtain h | rfl := (Nat.lt_succ_iff.mp h).lt_or_eq
    · exact ih h hj' (h'.trans (Nat.le_succ k))
    · exact h'

private theorem sum_count_eq_zero (ht : t.IsTableau) {x k : ℕ} (h : x < k) :
    ∑ r ∈ range x, (t.row r).count k = 0 := by
  induction x generalizing k with
  | zero => simp
  | succ x ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
    exact Nat.le_zero.mp ((ht.lattice x k).trans (ih (by omega)).le)

private theorem entry_le (ht : t.IsTableau) {r j : ℕ} (hj : j < (t.row r).length) :
    t.entry (r, j) ≤ r + 1 := by
  by_contra! h
  have := sum_eq_zero_iff.mp (sum_count_eq_zero ht h) r (by simp)
  exact List.count_eq_zero.mp this (entry_eq hj ▸ List.getElem_mem hj)

private theorem inColumn_iff {j i : ℕ} :
    t.InColumn j (i + 1) ↔ ∃ r, j < (t.row r).length ∧ t.entry (r, j) = i + 1 := by
  constructor
  · rintro ⟨l, hl, h⟩
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
    have hrow : t.row r = t[r] := by rw [row, List.getD_eq_getElem _ _ hr]
    refine ⟨r, ?_, by rw [entry, hrow, h]⟩
    rw [hrow]
    by_contra hj
    simp [List.getElem?_eq_none (not_lt.mp hj)] at h
  · rintro ⟨r, hj, h⟩
    refine ⟨t.row r, ?_, h⟩
    have hr : r < t.length := by
      by_contra hr
      simp [row, List.getElem?_eq_none (not_lt.mp hr)] at hj
    rw [row, List.getD_eq_getElem _ _ hr]
    exact List.getElem_mem hr

private theorem InColumn.lt_length (ht : t.IsTableau) {j i : ℕ} (h : t.InColumn j (i + 1)) :
    j < (t.row i).length := by
  obtain ⟨r, hj, h⟩ := inColumn_iff.mp h
  have := entry_le ht hj
  exact hj.trans_le (length_anti ht (by omega))

private theorem lt_width (ht : t.IsTableau) {r j : ℕ} (h : j < (t.row r).length) : j < t.width :=
  h.trans_le (length_anti ht (Nat.zero_le r))

/-- The positive entries `k + 1` in the first rows, counted by their columns. -/
private theorem sum_count_eq_card (ht : t.IsTableau) (x k : ℕ) :
    ∑ r ∈ range x, (t.row r).count (k + 1) =
      #{j ∈ range t.width | ∃ r < x, j < (t.row r).length ∧ t.entry (r, j) = k + 1} := by
  have h : {j ∈ range t.width | ∃ r < x, j < (t.row r).length ∧ t.entry (r, j) = k + 1} =
      (range x).biUnion fun r ↦ {j ∈ range (t.row r).length | t.entry (r, j) = k + 1} := by
    ext j
    simp only [mem_filter, mem_range, mem_biUnion]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨have ⟨r, _, hj, _⟩ := h; lt_width ht hj, h⟩⟩
  rw [h, card_biUnion]
  · refine sum_congr rfl fun r _ ↦ ?_
    rw [← countP_row_eq_card t r (· = k + 1), List.count_eq_countP]
    exact List.countP_congr fun _ _ ↦ by simp
  · have key {r r' j : ℕ} (hr : r < r') (h' : j < (t.row r').length)
        (h : t.entry (r, j) = k + 1) (h'' : t.entry (r', j) = k + 1) : False := by
      have := entry_strict ht hr h' h''.le
      omega
    refine fun r _ r' _ hr ↦ disjoint_left.mpr fun j h h' ↦ ?_
    simp only [mem_filter, mem_range] at h h'
    obtain hr | hr := Nat.lt_or_gt_of_ne hr
    exacts [key hr h'.1 h.2 h'.2, key hr h.1 h'.2 h.2]

end Entries

/-! ### The two properties of the array -/

section Array

/-- The number of the columns from `v` on that contain the entry `i + 1`. -/
private def later (t : Filling) (i v : ℕ) : ℕ :=
  #{j ∈ range t.width | v ≤ j ∧ t.InColumn j (i + 1)}

/-- The first property. The number of ones in the columns from `v` on decreases weakly from each
row of the array to the next. -/
private theorem later_succ_le (ht : t.IsTableau) (i v : ℕ) : later t (i + 1) v ≤ later t i v := by
  obtain h | ⟨j₀, hj₀⟩ :=
    {j ∈ range t.width | v ≤ j ∧ t.InColumn j (i + 1 + 1)}.eq_empty_or_nonempty
  · simp [later, h]
  -- The last row `r` with an entry `i + 2` in one of these columns.
  let S := {r ∈ range t.length | ∃ j < (t.row r).length, v ≤ j ∧ t.entry (r, j) = i + 1 + 1}
  have hS : S.Nonempty := by
    obtain ⟨hv, hj⟩ := (mem_filter.mp hj₀).2
    obtain ⟨r, hr, he⟩ := inColumn_iff.mp hj
    exact ⟨r, mem_filter.mpr ⟨mem_range.mpr ((lt_length_iff ht).mpr (by omega)), j₀, hr, hv, he⟩⟩
  obtain ⟨r, hr, hmax⟩ := S.exists_max_image id hS
  obtain ⟨-, j₁, hj₁, hv₁, he₁⟩ := mem_filter.mp hr
  let X := {j ∈ range t.width | ∃ s < r, j < (t.row s).length ∧ t.entry (s, j) = i + 1}
  let Y := {j ∈ range t.width | ∃ s < r + 1, j < (t.row s).length ∧ t.entry (s, j) = i + 1 + 1}
  have hYX : #Y ≤ #X := by
    rw [← sum_count_eq_card ht, ← sum_count_eq_card ht]
    exact ht.lattice r i
  have hlt : #{j ∈ X | ¬ v ≤ j} ≤ #{j ∈ Y | ¬ v ≤ j} := by
    refine card_le_card fun j hj ↦ ?_
    simp only [X, Y, mem_filter, mem_range] at hj ⊢
    obtain ⟨⟨hw, s, hs, hjs, he⟩, hv⟩ := hj
    have hjr : j < (t.row r).length := by omega
    refine ⟨⟨hw, r, Nat.lt_succ_self r, hjr, ?_⟩, hv⟩
    have h₁ := entry_mono ht (show j ≤ j₁ by omega) hj₁
    by_contra h₂
    have := entry_strict ht hs hjr (k := i) (by omega)
    omega
  have h₁ : later t (i + 1) v ≤ #{j ∈ Y | v ≤ j} := by
    refine card_le_card fun j hj ↦ ?_
    simp only [Y, mem_filter, mem_range] at hj ⊢
    obtain ⟨hw, hv, hj⟩ := hj
    obtain ⟨s, hs, he⟩ := inColumn_iff.mp hj
    refine ⟨⟨hw, s, Nat.lt_succ_of_le (hmax s ?_), hs, he⟩, hv⟩
    exact mem_filter.mpr ⟨mem_range.mpr ((lt_length_iff ht).mpr (by omega)), j, hs, hv, he⟩
  have h₂ : #{j ∈ X | v ≤ j} ≤ later t i v := by
    refine card_le_card fun j hj ↦ ?_
    simp only [X, mem_filter, mem_range] at hj ⊢
    obtain ⟨⟨hw, s, -, hs, he⟩, hv⟩ := hj
    exact ⟨hw, hv, inColumn_iff.mpr ⟨s, hs, he⟩⟩
  have hX := card_filter_add_card_filter_not (s := X) (p := fun j ↦ v ≤ j)
  have hY := card_filter_add_card_filter_not (s := Y) (p := fun j ↦ v ≤ j)
  omega

private theorem later_anti (ht : t.IsTableau) (v : ℕ) : Antitone fun i ↦ later t i v :=
  antitone_nat_of_succ_le fun i ↦ later_succ_le ht i v

private theorem later_eq (ht : t.IsTableau) (i v : ℕ) :
    later t i v = later t i (v + 1) + if t.InColumn v (i + 1) then 1 else 0 := by
  have h : {j ∈ range t.width | v ≤ j ∧ t.InColumn j (i + 1)} =
      {j ∈ range t.width | v + 1 ≤ j ∧ t.InColumn j (i + 1)} ∪
        {j ∈ range t.width | j = v ∧ t.InColumn j (i + 1)} := by
    ext j
    simp only [mem_union, mem_filter, mem_range]
    rw [← and_or_left, ← or_and_right]
    refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ by omega
  rw [later, h, card_union_of_disjoint (disjoint_filter.mpr fun j _ h h' ↦ by omega)]
  congr 1
  split_ifs with hv
  · refine card_eq_one.mpr ⟨v, ext fun j ↦ ?_⟩
    simp only [mem_filter, mem_range, mem_singleton]
    exact ⟨fun h ↦ h.2.1, by rintro rfl; exact ⟨lt_width ht (hv.lt_length ht), rfl, hv⟩⟩
  · refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j _ h ↦ hv (h.1 ▸ h.2))

private theorem add_later_lt (ht : t.IsTableau) {i k : ℕ} (hk : k < (t.row i).length)
    (h : ¬ t.InColumn k (i + 1)) : k + later t i k < (t.row i).length := by
  have : later t i k ≤ #(Ioo k (t.row i).length) := card_le_card fun j hj ↦ by
    simp only [mem_filter, mem_range, mem_Ioo] at hj ⊢
    exact ⟨lt_of_le_of_ne hj.2.1 fun he ↦ h (he ▸ hj.2.2), hj.2.2.lt_length ht⟩
  rw [Nat.card_Ioo] at this
  omega

/-- The number of the zeros of column `k` of the array in the rows from `i₀` on. -/
private def zerosBelow (t : Filling) (k i₀ : ℕ) : ℕ :=
  #{i ∈ range t.length | i₀ ≤ i ∧ k < (t.row i).length ∧ ¬ t.InColumn k (i + 1)}

/-- The number of the entries at most `i₀` in column `k`. -/
private def smallEntries (t : Filling) (k i₀ : ℕ) : ℕ :=
  #{r ∈ range t.length | k < (t.row r).length ∧ t.entry (r, k) ≤ i₀}

private theorem filter_lt_length (ht : t.IsTableau) (k : ℕ) :
    ∃ h ≤ t.length, ∀ i, k < (t.row i).length ↔ i < h := by
  refine ⟨t.boundary.output.colLen k, ?_, fun i ↦ ?_⟩
  · by_contra! h
    have := (YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h))
    rw [ht.rowLen_output] at this
    exact lt_irrefl _ ((lt_length_iff ht).mpr (by omega))
  · rw [← ht.rowLen_output, ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]

private theorem zerosBelow_add (ht : t.IsTableau) {k i₀ : ℕ}
    (hi : ∀ i < i₀, k < (t.row i).length) : zerosBelow t k i₀ + i₀ = smallEntries t k i₀ := by
  obtain ⟨h, hh, hlen⟩ := filter_lt_length ht k
  have hi₀ : i₀ ≤ h := by
    by_contra! hlt
    exact lt_irrefl h ((hlen h).mp (hi h hlt))
  have hcard : #{r ∈ range h | i₀ < t.entry (r, k)} = #{i ∈ Ico i₀ h | t.InColumn k (i + 1)} := by
    refine card_bij (fun r _ ↦ t.entry (r, k) - 1) (fun r hr ↦ ?_) (fun r hr r' hr' he ↦ ?_)
      fun i hi ↦ ?_
    · simp only [mem_filter, mem_range, mem_Ico] at hr ⊢
      have hk := (hlen r).mpr hr.1
      have := entry_le ht hk
      exact ⟨by omega, inColumn_iff.mpr ⟨r, hk, by omega⟩⟩
    · simp only [mem_filter, mem_range] at hr hr'
      have key {r r' : ℕ} (hr' : r' < h) (h₀ : i₀ < t.entry (r', k))
          (he : t.entry (r, k) = t.entry (r', k)) : ¬ r < r' := fun hlt ↦ by
        have := entry_strict ht hlt ((hlen r').mpr hr') (k := t.entry (r', k) - 1) (by omega)
        omega
      have he : t.entry (r, k) = t.entry (r', k) := by omega
      exact le_antisymm (not_lt.mp (key hr.1 hr.2 he.symm)) (not_lt.mp (key hr'.1 hr'.2 he))
    · simp only [mem_filter, mem_Ico] at hi
      obtain ⟨r, hr, he⟩ := inColumn_iff.mp hi.2
      exact ⟨r, by simp only [mem_filter, mem_range]; exact ⟨(hlen r).mp hr, by omega⟩, by omega⟩
  have h₁ := card_filter_add_card_filter_not (s := range h) (p := fun r ↦ i₀ < t.entry (r, k))
  have h₂ := card_filter_add_card_filter_not (s := Ico i₀ h) (p := fun i ↦ t.InColumn k (i + 1))
  have h₃ : zerosBelow t k i₀ = #{i ∈ Ico i₀ h | ¬ t.InColumn k (i + 1)} := by
    refine congrArg card (ext fun i ↦ ?_)
    simp only [mem_filter, mem_range, mem_Ico, hlen]
    exact ⟨fun h ↦ ⟨⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩, fun h ↦ ⟨by omega, h.1.1, h.1.2, h.2⟩⟩
  have h₄ : smallEntries t k i₀ = #{r ∈ range h | ¬ i₀ < t.entry (r, k)} := by
    refine congrArg card (ext fun r ↦ ?_)
    simp only [mem_filter, mem_range, hlen, not_lt]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
  rw [card_range] at h₁
  rw [Nat.card_Ico] at h₂
  omega

/-- The second property. The number of zeros in the rows from `i₀` on decreases weakly from each
column of the array to the next. -/
private theorem zerosBelow_succ_le (ht : t.IsTableau) (k i₀ : ℕ) :
    zerosBelow t (k + 1) i₀ ≤ zerosBelow t k i₀ := by
  by_cases h : ∀ i < i₀, k + 1 < (t.row i).length
  · have h₁ := zerosBelow_add ht h
    have h₂ := zerosBelow_add ht fun i hi ↦ (Nat.lt_succ_self k).trans (h i hi)
    have : smallEntries t (k + 1) i₀ ≤ smallEntries t k i₀ := card_le_card fun r hr ↦ by
      simp only [mem_filter] at hr ⊢
      exact ⟨hr.1, by omega, (entry_mono ht (Nat.le_succ k) hr.2.1).trans hr.2.2⟩
    omega
  · push Not at h
    obtain ⟨i, hi, hk⟩ := h
    refine (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i' _ h' ↦ ?_)).trans_le (Nat.zero_le _)
    have := length_anti ht (show i ≤ i' by omega)
    omega

end Array

/-! ### The dual -/

section Dual

private theorem lt_countP_length (ht : t.IsTableau) {i j : ℕ} :
    i < t.countP (fun r ↦ j < r.length) ↔ j < (t.row i).length := by
  by_cases hi : i < t.length
  · rw [row, List.getD_eq_getElem _ _ hi]
    refine lt_countP_iff (p := fun r ↦ j < r.length) (List.pairwise_iff_getElem.mpr ?_) hi
    intro i i' hi hi' h hj
    have := length_anti ht h.le
    rw [row, row, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at this
    exact hj.trans_le this
  · refine iff_of_false (fun h ↦ hi (h.trans_le List.countP_le_length)) fun h ↦ hi ?_
    exact (lt_length_iff ht).mpr (by omega)

private theorem row_dual (ht : t.IsTableau) (j : ℕ) : t.dual.row j =
    (List.range (t.countP fun r ↦ j < r.length)).map fun i ↦ (t.dualColumn i).getD j 0 := by
  by_cases hj : j < t.width
  · simp [row, dual, hj]
  · have h : t.countP (fun r ↦ j < r.length) = 0 := by
      by_contra h
      exact hj ((lt_countP_length ht).mp (Nat.pos_of_ne_zero h))
    simp [row, dual, hj, h]

/-- The entries of the dual in terms of the array. -/
private theorem dualColumn_lt_iff (ht : t.IsTableau) {i j : ℕ} (hj : j < (t.row i).length) (v : ℕ) :
    (t.dualColumn i).getD j 0 < v + 1 ↔ j < v + later t i v := by
  set n := (t.row i).length with hn
  set ones := (List.range n).filter fun j ↦ ¬ t.InColumn j (i + 1) with hones
  have hcol : t.dualColumn i = List.replicate (n - ones.length) 0 ++ ones.map (· + 1) := rfl
  have hle : ones.length ≤ n := (List.length_filter_le _ _).trans_eq List.length_range
  have hlen : (t.dualColumn i).length = n := by simp [hcol, hle]
  have hs : (t.dualColumn i).Pairwise (· ≤ ·) := by
    rw [hcol, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (.inr le_rfl), List.pairwise_map.mpr ?_, ?_⟩
    · exact (List.pairwise_lt_range.filter _).imp fun h ↦ by omega
    · intro a ha b _
      exact (List.eq_of_mem_replicate ha).trans_le (Nat.zero_le b)
  rw [List.getD_eq_getElem _ _ (hj.trans_eq hlen.symm), ← lt_countP_iff (p := (· < v + 1))
    (hs.imp fun h h' ↦ lt_of_le_of_lt h h') (hj.trans_eq hlen.symm)]
  have h₁ : ones.length = #{j ∈ range n | ¬ t.InColumn j (i + 1)} := by
    rw [hones, ← List.countP_eq_length_filter]
    exact countP_range n fun j ↦ ¬ t.InColumn j (i + 1)
  have h₂ : (ones.map (· + 1)).countP (· < v + 1) =
      #{j ∈ range n | j < v ∧ ¬ t.InColumn j (i + 1)} := by
    rw [hones, List.countP_map, List.countP_filter, ← countP_range]
    exact List.countP_congr fun _ _ ↦ by simp
  have h₃ : later t i v = #{j ∈ range n | ¬ j < v ∧ t.InColumn j (i + 1)} := by
    refine congrArg card (ext fun j ↦ ?_)
    simp only [mem_filter, mem_range, not_lt]
    exact ⟨fun h ↦ ⟨h.2.2.lt_length ht, h.2⟩, fun h ↦ ⟨lt_width ht h.1, h.2⟩⟩
  have h₄ := card_filter_add_card_filter_not (s := range n) (p := fun j ↦ t.InColumn j (i + 1))
  have h₅ := card_filter_add_card_filter_not (s := {j ∈ range n | t.InColumn j (i + 1)})
    (p := fun j ↦ j < v)
  have h₆ := card_filter_add_card_filter_not (s := {j ∈ range n | j < v})
    (p := fun j ↦ t.InColumn j (i + 1))
  have h₇ : {j ∈ range n | j < v} = range (min n v) := by ext; simp
  rw [filter_filter, filter_filter] at h₅ h₆
  rw [card_range] at h₄
  rw [h₇, card_range] at h₆
  simp only [and_comm (a := t.InColumn _ _)] at h₅
  rw [hcol, List.countP_append, List.countP_replicate, h₂, h₁, h₃]
  simp only [Nat.zero_lt_succ, decide_true, ite_true]
  omega

private theorem countP_row_dual (ht : t.IsTableau) (j : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (t.dual.row j).countP P =
      #{i ∈ range t.length | j < (t.row i).length ∧ P ((t.dualColumn i).getD j 0)} := by
  rw [row_dual ht, List.countP_map]
  refine (countP_range _ fun i ↦ P ((t.dualColumn i).getD j 0)).trans
    (congrArg card (ext fun i ↦ ?_))
  simp only [mem_filter, mem_range, lt_countP_length ht]
  exact ⟨fun h ↦ ⟨(lt_length_iff ht).mpr (by omega), h⟩, fun h ↦ h.2⟩

private theorem countP_row_dual_lt (ht : t.IsTableau) (j v : ℕ) :
    (t.dual.row j).countP (· < v + 1) =
      #{i ∈ range t.length | j < (t.row i).length ∧ j < v + later t i v} := by
  rw [countP_row_dual ht]
  exact congrArg card (filter_congr fun i _ ↦ and_congr_right fun h ↦ dualColumn_lt_iff ht h v)

/-- The number of the entries `k + 1` in the first rows of the dual. -/
private theorem sum_count_dual (ht : t.IsTableau) (x k : ℕ) :
    ∑ r ∈ range x, (t.dual.row r).count (k + 1) = #{i ∈ range t.length |
      (k < (t.row i).length ∧ ¬ t.InColumn k (i + 1)) ∧ k + later t i k < x} := by
  rw [card_eq_sum_card_fiberwise (f := fun i ↦ k + later t i k) (t := range x) fun i hi ↦ by
    simpa using (mem_filter.mp hi).2.2]
  refine sum_congr rfl fun r hr ↦ ?_
  have : (t.dual.row r).count (k + 1) = (t.dual.row r).countP (· = k + 1) :=
    List.count_eq_countP.trans (List.countP_congr fun _ _ ↦ by simp)
  rw [this, countP_row_dual ht, filter_filter]
  refine congrArg card (filter_congr fun i _ ↦ ?_)
  have hr := mem_range.mp hr
  have hl := later_eq ht i k
  constructor
  · rintro ⟨hi, he⟩
    have h₁ := (dualColumn_lt_iff ht hi (k + 1)).mp (by omega)
    have h₂ := (dualColumn_lt_iff ht hi k).not.mp (by omega)
    split_ifs at hl with hc
    · omega
    · exact ⟨⟨⟨by omega, hc⟩, by omega⟩, by omega⟩
  · rintro ⟨⟨⟨hk, hc⟩, -⟩, rfl⟩
    rw [ite_eq_right hc] at hl
    have hi := add_later_lt ht hk hc
    have h₁ := (dualColumn_lt_iff ht hi (k + 1)).mpr (by omega)
    have h₂ := (dualColumn_lt_iff ht hi k).not.mpr (by omega)
    exact ⟨hi, by omega⟩

/-- The dual of a tableau is a tableau. -/
theorem IsTableau.dual (ht : t.IsTableau) : t.dual.IsTableau where
  row_ne r hr := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    have := (lt_countP_length ht (i := 0)).mpr (List.mem_range.mp hj)
    simpa using this.ne'
  row_weak r hr := by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr
    refine List.pairwise_map.mpr (List.pairwise_lt_range.imp_of_mem fun {i i'} hi hi' h ↦ ?_)
    have hi := (lt_countP_length ht).mp (List.mem_range.mp hi)
    have hi' := (lt_countP_length ht).mp (List.mem_range.mp hi')
    rw [← Nat.lt_succ_iff, Nat.succ_eq_add_one, dualColumn_lt_iff ht hi]
    have := (dualColumn_lt_iff ht hi' _).mp (Nat.lt_succ_self _)
    exact this.trans_le (Nat.add_le_add_left (later_anti ht _ h.le) _)
  zeros j := by
    have h (r : List ℕ) : r.count 0 = r.countP (· < 0 + 1) :=
      List.count_eq_countP.trans (List.countP_congr fun _ _ ↦ by simp)
    rw [h, h, countP_row_dual_lt ht, countP_row_dual_lt ht]
    refine card_le_card fun i hi ↦ ?_
    simp only [mem_filter] at hi ⊢
    exact ⟨hi.1, by omega, by omega⟩
  column j k := by
    simp only [← Nat.lt_succ_iff (n := k + 1), Nat.succ_eq_add_one]
    rw [countP_row_dual_lt ht, countP_row_dual_lt ht]
    refine card_le_card fun i hi ↦ ?_
    have := later_eq ht i k
    simp only [mem_filter] at hi ⊢
    exact ⟨hi.1, by omega, by omega⟩
  lattice j k := by
    rw [sum_count_dual ht, sum_count_dual ht]
    by_cases h : ∃ i, k + later t i (k + 1) < j
    · refine le_trans (card_le_card fun i hi ↦ ?_) ((zerosBelow_succ_le ht k (Nat.find h)).trans
        (card_le_card fun i hi ↦ ?_))
      · simp only [mem_filter] at hi ⊢
        exact ⟨hi.1, Nat.find_min' h (by omega), hi.2.1⟩
      · simp only [mem_filter] at hi ⊢
        have h₁ := later_anti ht (k + 1) hi.2.1
        have h₂ := Nat.find_spec h
        have h₃ := later_eq ht i k
        rw [ite_eq_right hi.2.2.2] at h₃
        simp only at h₁
        exact ⟨hi.1, hi.2.2, by omega⟩
    · refine (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i _ h' ↦ h ⟨i, ?_⟩)).trans_le
        (Nat.zero_le _)
      omega

private theorem card_filter_rowLen {D : YoungDiagram} {n j : ℕ} (h : ∀ i, j < D.rowLen i → i < n) :
    #{i ∈ range n | j < D.rowLen i} = D.colLen j := by
  rw [← card_range (D.colLen j)]
  refine congrArg card (ext fun i ↦ ?_)
  rw [mem_filter, mem_range, mem_range, ← YoungDiagram.mem_iff_lt_colLen,
    YoungDiagram.mem_iff_lt_rowLen]
  exact and_iff_right_of_imp (h i)

private theorem count_flatten (t : Filling) (k : ℕ) :
    t.flatten.count k = ∑ r ∈ range t.length, (t.row r).count k := by
  induction t with
  | nil => simp
  | cons r t ih =>
    rw [List.flatten_cons, List.count_append, ih, List.length_cons, sum_range_succ', add_comm]
    rfl

private theorem rowLen_right_eq (ht : t.IsTableau) (i : ℕ) :
    t.boundary.right.rowLen i = later t i 0 := by
  rw [ht.rowLen_right, count_flatten, sum_count_eq_card ht]
  refine congrArg card (filter_congr fun j _ ↦ ?_)
  rw [inColumn_iff]
  exact ⟨fun ⟨r, _, h⟩ ↦ ⟨Nat.zero_le _, r, h⟩,
    fun ⟨_, r, h⟩ ↦ ⟨r, (lt_length_iff ht).mpr (by omega), h⟩⟩

/-- The boundary of the dual of a tableau with boundary `(λ, μ, ν)` is `(μ', λ', ν')`. -/
theorem IsTableau.boundary_dual (ht : t.IsTableau) :
    t.dual.boundary = swapInputs t.boundary.transpose := by
  have hz (r : List ℕ) : r.count 0 = r.countP (· < 0 + 1) :=
    List.count_eq_countP.trans (List.countP_congr fun _ _ ↦ by simp)
  have h₁ : t.dual.boundary.left = t.boundary.right.transpose := by
    refine YoungDiagram.rowLen_injective (funext fun j ↦ ?_)
    have h (i) (hj : j < t.boundary.right.rowLen i) : j < (t.row i).length := by
      rw [rowLen_right_eq ht] at hj
      refine hj.trans_le ((card_le_card fun j hj ↦ ?_).trans_eq (card_range _))
      exact mem_range.mpr ((mem_filter.mp hj).2.2.lt_length ht)
    rw [ht.dual.rowLen_left, hz, countP_row_dual_lt ht, YoungDiagram.rowLen_transpose,
      ← card_filter_rowLen (n := t.length) fun i hj ↦
        (lt_length_iff ht).mpr (by have := h i hj; omega)]
    refine congrArg card (filter_congr fun i _ ↦ ?_)
    rw [zero_add, ← rowLen_right_eq ht]
    exact and_iff_right_of_imp (h i)
  have h₂ : t.dual.boundary.right = t.boundary.left.transpose := by
    refine YoungDiagram.rowLen_injective (funext fun k ↦ ?_)
    have h₀ (r) : k < t.boundary.left.rowLen r ↔ k < (t.row r).length ∧ t.entry (r, k) ≤ 0 := by
      rw [ht.rowLen_left, hz, ← Nat.lt_succ_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ (entry_lt_iff ht h.1).mp h.2⟩
      have hk := h.trans_le List.countP_le_length
      exact ⟨hk, (entry_lt_iff ht hk).mpr h⟩
    have h₁ : zerosBelow t k 0 = smallEntries t k 0 :=
      zerosBelow_add ht (i₀ := 0) fun i hi ↦ absurd hi (Nat.not_lt_zero i)
    rw [ht.dual.rowLen_right, count_flatten, sum_count_dual ht, YoungDiagram.rowLen_transpose,
      ← card_filter_rowLen (n := t.length) fun r hr ↦
        (lt_length_iff ht).mpr (by have := ((h₀ r).mp hr).1; omega)]
    simp only [h₀]
    refine Eq.trans (congrArg card (filter_congr fun i _ ↦ ?_)) h₁
    refine ⟨fun h ↦ ⟨Nat.zero_le _, h.1⟩, fun h ↦ ⟨h.2, ?_⟩⟩
    exact (add_later_lt ht h.2.1 h.2.2).trans_le
      ((length_anti ht (Nat.zero_le i)).trans_eq (by simp [Filling.dual, width]))
  have h₃ : t.dual.boundary.output = t.boundary.output.transpose := by
    refine YoungDiagram.rowLen_injective (funext fun j ↦ eq_of_forall_lt_iff fun i ↦ ?_)
    rw [ht.dual.rowLen_output, row_dual ht, List.length_map, List.length_range,
      lt_countP_length ht, YoungDiagram.rowLen_transpose, ← YoungDiagram.mem_iff_lt_colLen,
      YoungDiagram.mem_iff_lt_rowLen, ht.rowLen_output]
  exact congr (congr (congrArg _ h₁) h₂) h₃

/-- The dual of the tableau with the rows `01`, `0` and `2` has the rows `001` and `1`. -/
example : dual [[0, 1], [0], [2]] = [[0, 0, 1], [1]] := by decide

end Dual

end QtSelection.ContentRule.Filling
