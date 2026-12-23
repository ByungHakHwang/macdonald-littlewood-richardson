import QtSelection.ContentRule.Pieces
import QtSelection.ContentRule.Walks

/-!
# The hive of a tableau

The hive of a Littlewood–Richardson tableau has the value at `(j, i)` that is the number of
entries at most `j` in the first `i` rows. We show that it has the boundary of the tableau, that
it determines the tableau, and that it is the sum of the hives of the pieces.

We also bound the number of pieces from below. A graph has at least as many components as its
number of vertices minus its number of edges. A cell is the lower end of at most one edge of each
kind, and the cells of the first row are not lower ends. An edge of the second kind from an entry
`j + 1` goes to an entry `j` of the preceding row if one is available, and then it is also an edge
of the first kind. So the number of edges that are only of the second kind is at most the sum of
the negative parts of the flux at the lattice points.
-/

noncomputable section

namespace QtSelection.ContentRule

open Finset QtSelection.LR QtSelection.LR.Hive QtSelection.LR.Hive.Measure

namespace Filling

/-! ### The number of components -/

section Blocks

variable {α : Type*} [DecidableEq α] {vs : List α} {es : List (α × α)}

private theorem flatten_blocks_perm : (blocks vs es).flatten.Perm vs := by
  induction es with
  | nil => simp [blocks, ← List.flatMap_def]
  | cons e es ih =>
    refine List.Perm.trans ?_ ih
    simpa [blocks] using
      (List.filter_append_perm (fun b ↦ decide (e.1 ∈ b ∨ e.2 ∈ b)) (blocks vs es)).flatten

private theorem fst_mem_of_snd_mem (hes : ∀ e ∈ es, e.1 ∈ vs) {e : α × α} (he : e ∈ es)
    {b : List α} (hb : b ∈ blocks vs es) (h : e.2 ∈ b) : e.1 ∈ b := by
  induction es generalizing b with
  | nil => simp at he
  | cons d es ih =>
    have ih := @ih fun e he ↦ hes e (List.mem_cons_of_mem _ he)
    rcases List.mem_cons.mp hb with rfl | hb
    · rcases List.mem_cons.mp he with rfl | he
      · obtain ⟨c, hc, h⟩ := List.mem_flatten.mp
          ((flatten_blocks_perm (es := es)).mem_iff.mpr (hes e List.mem_cons_self))
        exact List.mem_flatten.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simp [h]⟩, h⟩
      · obtain ⟨c, hc, h⟩ := List.mem_flatten.mp h
        exact List.mem_flatten.mpr ⟨c, hc, ih he (List.mem_filter.mp hc).1 h⟩
    · obtain ⟨hb, hd⟩ := List.mem_filter.mp hb
      rcases List.mem_cons.mp he with rfl | he
      · simp [h] at hd
      · exact ih he hb h

/-- A graph has at least as many components as its number of vertices minus its number of
edges. -/
private theorem length_le_length_blocks_add (hvs : vs.Nodup) (hes : ∀ e ∈ es, e.1 ∈ vs) :
    vs.length ≤ (blocks vs es).length + #es.toFinset := by
  induction es with
  | nil => simp [blocks]
  | cons e es ih =>
    have hes' := fun e he ↦ hes e (List.mem_cons_of_mem _ he)
    have ih := ih hes'
    have hone (x : α) : (blocks vs es).countP (x ∈ ·) ≤ 1 := by
      refine le_trans ?_ (List.nodup_iff_count_le_one.mp
        ((flatten_blocks_perm (es := es)).nodup_iff.mpr hvs) x)
      rw [List.count_flatten]
      induction blocks vs es with
      | nil => simp
      | cons b L ih =>
        have := List.count_pos_iff (a := x) (l := b)
        rw [List.countP_cons, List.map_cons, List.sum_cons]
        split_ifs with h
        · have := this.mpr (of_decide_eq_true h); omega
        · omega
    have hlen : (blocks vs (e :: es)).length +
        (blocks vs es).countP (fun b ↦ e.1 ∈ b ∨ e.2 ∈ b) = (blocks vs es).length + 1 := by
      rw [List.length_eq_countP_add_countP (l := blocks vs es) fun b ↦ e.1 ∈ b ∨ e.2 ∈ b, blocks,
        List.length_cons, ← List.countP_eq_length_filter]
      simp only [decide_not, decide_eq_true_eq]
      omega
    rw [List.toFinset_cons]
    by_cases he : e ∈ es
    · have : (blocks vs es).countP (fun b ↦ e.1 ∈ b ∨ e.2 ∈ b) ≤ (blocks vs es).countP (e.1 ∈ ·) :=
        List.countP_mono_left fun b hb h ↦ by
          simpa using (of_decide_eq_true h).elim id (fst_mem_of_snd_mem hes' he hb)
      rw [insert_eq_of_mem (List.mem_toFinset.mpr he)]
      have := hone e.1
      omega
    · rw [card_insert_of_notMem (by simpa using he)]
      have : (blocks vs es).countP (fun b ↦ e.1 ∈ b ∨ e.2 ∈ b) ≤
          (blocks vs es).countP (e.1 ∈ ·) + (blocks vs es).countP (e.2 ∈ ·) := by
        induction blocks vs es with
        | nil => simp
        | cons b L ih =>
          simp only [List.countP_cons, decide_eq_true_eq]
          split_ifs <;> first | omega | tauto
      have := hone e.1
      have := hone e.2
      omega

end Blocks

/-! ### The edges -/

section Edges

private theorem of_mem_join {α : Type*} [DecidableEq α] {r : α → α → Prop} [DecidableRel r]
    {xs free : List α} {x y : α} (h : (x, y) ∈ join r xs free) : x ∈ xs ∧ y ∈ free ∧ r x y := by
  induction xs generalizing free with
  | nil => simp [join] at h
  | cons z xs ih =>
    unfold join at h
    split at h
    · simp [ih h]
    · next w hw =>
      rcases List.mem_cons.mp h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨List.mem_cons_self, List.mem_of_find?_eq_some hw, by
          simpa using List.find?_some hw⟩
      · obtain ⟨h₁, h₂, h₃⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ h₁, List.mem_of_mem_erase h₂, h₃⟩

private theorem join_functional {α : Type*} [DecidableEq α] {r : α → α → Prop} [DecidableRel r]
    {xs free : List α} (hxs : xs.Nodup) {x y y' : α} (h : (x, y) ∈ join r xs free)
    (h' : (x, y') ∈ join r xs free) : y = y' := by
  induction xs generalizing free with
  | nil => simp [join] at h
  | cons z xs ih =>
    obtain ⟨hz, hxs⟩ := List.nodup_cons.mp hxs
    unfold join at h h'
    split at h
    · next hn =>
      simp only [hn] at h'
      exact ih hxs h h'
    · next w hw =>
      simp only [hw] at h'
      rcases List.mem_cons.mp h with h | h <;> rcases List.mem_cons.mp h' with h' | h'
      · rw [(Prod.mk.inj h).2, (Prod.mk.inj h').2]
      · exact (hz ((Prod.mk.inj h).1 ▸ (of_mem_join h').1)).elim
      · exact (hz ((Prod.mk.inj h').1 ▸ (of_mem_join h).1)).elim
      · exact ih hxs h h'

variable {t : Filling} {x y : ℕ × ℕ}

private theorem mem_of_edgeA (h : (x, y) ∈ t.edgesA) : x ∈ t.cells ∧ y ∈ t.cells ∧ t.RuleA x y :=
  have ⟨h₁, h₂, h₃⟩ := of_mem_join h
  ⟨h₁, List.mem_reverse.mp h₂, h₃⟩

private theorem mem_of_edgeB (h : (x, y) ∈ t.edgesB) : x ∈ t.cells ∧ y ∈ t.cells ∧ t.RuleB x y :=
  have ⟨h₁, h₂, h₃⟩ := of_mem_join h
  ⟨h₁, List.mem_reverse.mp h₂, h₃⟩

private theorem entry_mem_row (h : x ∈ t.cells) : t.entry x ∈ t.row x.1 := by
  have := mem_cells.mp h
  rw [entry, List.getD_eq_getElem _ _ this]
  exact List.getElem_mem this

private theorem fst_lt_length (h : x ∈ t.cells) : x.1 < t.length := by
  by_contra hi
  simpa [row, List.getElem?_eq_none (not_lt.mp hi)] using mem_cells.mp h

private theorem entry_le_entry (ht : t.IsTableau) {i j j' : ℕ} (h : j < j')
    (hj : (i, j') ∈ t.cells) : t.entry (i, j) ≤ t.entry (i, j') := by
  have hi : i < t.length := fst_lt_length hj
  have hw : (t.row i).Pairwise (· ≤ ·) := by
    rw [row, List.getD_eq_getElem _ _ hi]
    exact ht.row_weak _ (List.getElem_mem hi)
  have hj := mem_cells.mp hj
  simpa [entry, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (h.trans hj)] using
    List.pairwise_iff_getElem.mp hw j j' (h.trans hj) hj h

/-- Between a positive entry and the next larger entry in the next row, the two kinds of edges
agree. -/
private theorem mem_edgesA_iff (ht : t.IsTableau) (h₁ : y.1 + 1 = x.1)
    (h₂ : t.entry y + 1 = t.entry x) (h₃ : 1 ≤ t.entry y) :
    (x, y) ∈ t.edgesA ↔ (x, y) ∈ t.edgesB := by
  obtain ⟨i, j⟩ := x
  dsimp only at h₁
  induction j using Nat.strong_induction_on generalizing y with
  | _ j ih =>
  have hA {z : ℕ × ℕ} (hz : z.1 + 1 = i) (hzx : t.entry z + 1 = t.entry (i, j))
      (h : ((i, j), z) ∈ t.edgesB) (x' : ℕ × ℕ) (hx' : Before x' (i, j)) : (x', z) ∉ t.edgesA := by
    intro h'
    obtain ⟨i', j'⟩ := x'
    obtain ⟨-, -, hr, hr'⟩ := mem_of_edgeA h'
    obtain rfl : i' = i := hr.symm.trans hz
    have hlt : j' < j := by simpa [Before] using hx'
    have := entry_le_entry ht hlt (mem_of_edgeB h).1
    have := edgesB_injective h ((ih j' hlt (y := z) (by omega) (by omega) (by omega)).mp h')
    simp at this
    omega
  have hB {z : ℕ × ℕ} (hz : z.1 + 1 = i) (hzx : t.entry z + 1 = t.entry (i, j))
      (h : ((i, j), z) ∈ t.edgesA) (x' : ℕ × ℕ) (hx' : Before x' (i, j)) : (x', z) ∉ t.edgesB := by
    intro h'
    obtain ⟨i', j'⟩ := x'
    obtain ⟨-, -, hr, hr', hr''⟩ := mem_of_edgeB h'
    simp only [Before] at hx' hr''
    obtain rfl : i' = i := by omega
    have hlt : j' < j := by omega
    have := edgesA_injective h ((ih j' hlt (y := z) (by omega) (by omega) (by omega)).mpr h')
    simp at this
    omega
  constructor
  · intro h
    obtain ⟨hx, hy, hr⟩ := mem_of_edgeA h
    obtain ⟨z, hz⟩ := ht.exists_edgeB hx (by omega)
    obtain ⟨-, hz', hr'⟩ := mem_of_edgeB hz
    have hlt := hr'.2.2
    dsimp only at hlt
    rcases edgesB_nearest hz hy ⟨by omega, h₂, by simp; omega⟩ (hB h₁ h₂ h) with h' | h' | h'
    · rwa [h']
    · omega
    · have hz₂ := hr'.2.1
      rcases ht.edgesA_largest h hz' ⟨by simp; omega, by omega⟩ (hA (by omega) hz₂ hz) with
        h'' | h'' | h''
      · rwa [← h'']
      · omega
      · omega
  · intro h
    obtain ⟨hx, hy, hr⟩ := mem_of_edgeB h
    obtain ⟨z, hz⟩ := ht.exists_edgeA hx (by simp; omega)
    obtain ⟨-, hz', hr', hr''⟩ := mem_of_edgeA hz
    dsimp only at hr'
    rcases ht.edgesA_largest hz hy ⟨h₁, by omega⟩ (hA h₁ h₂ h) with h' | h' | h'
    · rwa [h']
    · omega
    · rcases edgesB_nearest h hz' ⟨by omega, by omega, by simp; omega⟩
        (hB hr' (by omega) hz) with h'' | h'' | h''
      · rwa [← h'']
      · omega
      · omega

/-! ### Counting the edges -/

private theorem card_cells (P : ℕ → Prop) [DecidablePred P] (i : ℕ) :
    #{c ∈ t.cells.toFinset | c.1 = i ∧ P (t.entry c)} = (t.row i).countP P := by
  have h : {c ∈ t.cells.toFinset | c.1 = i ∧ P (t.entry c)} =
      {j ∈ range (t.row i).length | P ((t.row i).getD j 0)}.map ⟨_, Prod.mk_right_injective i⟩ := by
    ext ⟨i', j⟩
    rw [mem_filter, List.mem_toFinset, mem_cells, mem_map]
    simp only [mem_filter, mem_range, entry]
    constructor
    · rintro ⟨h, rfl, hP⟩
      exact ⟨j, ⟨h, hP⟩, rfl⟩
    · rintro ⟨_, ⟨h, hP⟩, h'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      exact ⟨h, rfl, hP⟩
  rw [h, card_map]
  have hl (l : List ℕ) : l = (List.range l.length).map (l.getD · 0) :=
    List.ext_getElem (by simp) fun j h _ ↦ by simp [h]
  conv_rhs => rw [hl (t.row i), List.countP_map, List.countP_eq_length_filter]
  rfl

/-- The cell `x` is not joined to the preceding row by an edge of the second kind. -/
private abbrev Unjoined (t : Filling) (x : ℕ × ℕ) : Prop :=
  ∀ e ∈ t.edgesB, e.1 = x → e.2.1 + 1 ≠ x.1

private theorem Unjoined.ne (h : t.Unjoined x) (hxy : (x, y) ∈ t.edgesB) : y.1 + 1 ≠ x.1 :=
  h _ hxy rfl

/-- The number of entries `k + 2` of row `i + 1` that are not joined to the preceding row by edges
of the second kind is at most the number of all these entries minus the number of entries `k + 1`
of row `i`, or zero if this difference is negative. -/
private theorem card_unjoined_le (ht : t.IsTableau) (i k : ℕ) :
    #{x ∈ t.cells.toFinset | (x.1 = i + 1 ∧ t.entry x = k + 2) ∧ t.Unjoined x} ≤
      (t.row (i + 1)).count (k + 2) - (t.row i).count (k + 1) := by
  set U := {x ∈ t.cells.toFinset | (x.1 = i + 1 ∧ t.entry x = k + 2) ∧ t.Unjoined x} with hU
  set S := {x ∈ t.cells.toFinset | x.1 = i + 1 ∧ t.entry x = k + 2} with hS
  set R := {x ∈ t.cells.toFinset | x.1 = i ∧ t.entry x = k + 1} with hR
  have hSc : #S = (t.row (i + 1)).count (k + 2) := by
    rw [card_cells (· = k + 2)]
    exact List.countP_congr fun _ _ ↦ by simp
  have hRc : #R = (t.row i).count (k + 1) := by
    rw [card_cells (· = k + 1)]
    exact List.countP_congr fun _ _ ↦ by simp
  have hUS : U ⊆ S := fun x hx ↦ by
    simp only [hU, hS, mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.1⟩
  rcases U.eq_empty_or_nonempty with h₀ | ⟨x, hx⟩
  · simp [h₀]
  have key : #R ≤ #(S \ U) := by
    refine card_le_card_of_forall_subsingleton (fun y x ↦ (x, y) ∈ t.edgesB) (fun y hy ↦ ?_)
      fun x _ y hy y' hy' ↦ join_functional nodup_cells hy.2 hy'.2
    simp only [hU, hR, mem_filter, List.mem_toFinset] at hx hy
    obtain ⟨hx, ⟨hxi, hxk⟩, hxu⟩ := hx
    obtain ⟨hy, hyi, hyk⟩ := hy
    obtain ⟨x', hx', hxy⟩ : ∃ x', Before x' x ∧ (x', y) ∈ t.edgesB := by
      by_contra! hn
      obtain ⟨z, hz⟩ := ht.exists_edgeB hx (by omega)
      have hzi := (mem_of_edgeB hz).2.2.2.2
      have := hxu.ne hz
      rcases edgesB_nearest hz hy ⟨by omega, by omega, by omega⟩ hn with h | h | h
      · subst h; omega
      · omega
      · omega
    obtain ⟨hx'c, -, -, he, hlt⟩ := mem_of_edgeB hxy
    have hx'i : x'.1 = i + 1 := by unfold Before at hx'; omega
    refine ⟨x', ?_, hxy⟩
    simp only [hU, hS, mem_sdiff, mem_filter, List.mem_toFinset]
    exact ⟨⟨hx'c, hx'i, by omega⟩, fun h ↦ h.2.2.ne hxy (by omega)⟩
  rw [card_sdiff_of_subset hUS] at key
  have := card_le_card hUS
  omega

/-- The number of components is at least the number of columns minus the number of entries that are
greater than one and are not joined to the preceding row by edges of the second kind. -/
private theorem IsTableau.length_row_le (ht : t.IsTableau) : (t.row 0).length ≤
    t.components.length + #{x ∈ t.cells.toFinset | 2 ≤ t.entry x ∧ t.Unjoined x} := by
  have h := length_le_length_blocks_add (es := t.edges) nodup_cells fun e he ↦
    (List.mem_append.mp he).elim (fun h ↦ (mem_of_edgeA h).1) fun h ↦ (mem_of_edgeB h).1
  have hA : #t.edgesA.toFinset ≤ #{x ∈ t.cells.toFinset | ¬ x.1 = 0} := by
    refine card_le_card_of_injOn Prod.fst (fun e he ↦ ?_) fun e he e' he' h ↦ ?_
    · have := mem_of_edgeA (List.mem_toFinset.mp he)
      simp [this.1, ← this.2.2.1]
    · obtain ⟨x, y⟩ := e
      obtain ⟨x', y'⟩ := e'
      obtain rfl : x = x' := h
      rw [join_functional nodup_cells (List.mem_toFinset.mp he) (List.mem_toFinset.mp he')]
  have hB : #(t.edgesB.toFinset \ t.edgesA.toFinset) ≤
      #{x ∈ t.cells.toFinset | 2 ≤ t.entry x ∧ t.Unjoined x} := by
    refine card_le_card_of_injOn Prod.fst (fun e he ↦ ?_) fun e he e' he' h ↦ ?_
    · obtain ⟨x, y⟩ := e
      simp only [coe_sdiff, Set.mem_sdiff, mem_coe, List.mem_toFinset] at he
      obtain ⟨hx, -, h₁, h₂, -⟩ := mem_of_edgeB he.1
      simp only [coe_filter, Set.mem_ofPred_eq, List.mem_toFinset]
      refine ⟨hx, h₁, ?_⟩
      rintro ⟨_, z⟩ h rfl hz
      dsimp only at hz
      obtain rfl := join_functional nodup_cells he.1 h
      exact he.2 ((mem_edgesA_iff ht hz h₂ (by omega)).mpr h)
    · obtain ⟨x, y⟩ := e
      obtain ⟨x', y'⟩ := e'
      obtain rfl : x = x' := h
      simp only [coe_sdiff, Set.mem_sdiff, mem_coe, List.mem_toFinset] at he he'
      rw [join_functional nodup_cells he.1 he'.1]
  have h₀ := card_cells (t := t) (fun _ ↦ True) 0
  have hc := card_filter_add_card_filter_not (s := t.cells.toFinset) (·.1 = 0)
  rw [List.toFinset_card_of_nodup nodup_cells] at hc
  have hE : #t.edges.toFinset = #t.edgesA.toFinset + #(t.edgesB.toFinset \ t.edgesA.toFinset) := by
    rw [edges, List.toFinset_append, ← union_sdiff_self_eq_union,
      card_union_of_disjoint disjoint_sdiff]
  simp at h₀
  change t.cells.length ≤ t.components.length + _ at h
  omega

end Edges

end Filling

variable {n : ℕ} {t : Filling}

/-- The hive of a tableau. Its value at `(j, i)` is the number of entries at most `j` in the
first `i` rows. -/
def tableauLabels (n : ℕ) (t : Filling) : Vertex n → ℤ := fun p ↦
  ∑ r ∈ range p.val.2, ((t.row r).countP (· ≤ (p.val.1 : ℕ)) : ℤ)

/-- The labels of a tableau as real numbers. -/
def realLabels (n : ℕ) (t : Filling) : Vertex n → ℝ := fun p ↦ (tableauLabels n t p : ℝ)

/-! ### Numbers of entries -/

private theorem row_eq_nil {i : ℕ} (h : t.length ≤ i) : t.row i = [] := by
  simp [Filling.row, List.getElem?_eq_none h]

private theorem countP_le_zero (l : List ℕ) : l.countP (· ≤ 0) = l.count 0 :=
  List.countP_congr fun k _ ↦ by simp

private theorem countP_le_succ (l : List ℕ) (k : ℕ) :
    l.countP (· ≤ k + 1) = l.countP (· ≤ k) + l.count (k + 1) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons, List.count_cons, ih, decide_eq_true_eq, beq_iff_eq]
    split_ifs <;> omega

private theorem sum_count_eq_zero (ht : t.IsTableau) {x k : ℕ} (h : x < k) :
    ∑ r ∈ range x, (t.row r).count k = 0 := by
  induction x generalizing k with
  | zero => simp
  | succ x ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
    exact Nat.le_zero.mp ((ht.lattice x k).trans (ih (by omega)).le)

private theorem le_of_mem_row (ht : t.IsTableau) {i k : ℕ} (hk : k ∈ t.row i) : k ≤ i + 1 := by
  by_contra h
  exact List.count_eq_zero.mp (sum_eq_zero_iff.mp (sum_count_eq_zero ht (not_le.mp h)) i
    (self_mem_range_succ i)) hk

private theorem countP_row_eq_length (ht : t.IsTableau) {i j : ℕ} (h : i < j) :
    (t.row i).countP (· ≤ j) = (t.row i).length :=
  List.countP_eq_length.mpr fun _ hk ↦ decide_eq_true ((le_of_mem_row ht hk).trans h)

private theorem count_flatten (hn : t.length ≤ n) (k : ℕ) :
    t.flatten.count k = ∑ r ∈ range n, (t.row r).count k := by
  rw [← sum_subset (range_subset_range.mpr hn) fun r _ hr ↦ by
    rw [row_eq_nil (by simpa using hr), List.count_nil]]
  clear hn
  induction t with
  | nil => simp
  | cons r t ih =>
    rw [List.flatten_cons, List.count_append, ih, List.length_cons, sum_range_succ', add_comm]
    rfl

/-- A tableau is determined by the numbers of entries in its rows. -/
private theorem eq_of_count (ht : t.IsTableau) {s : Filling} (hs : s.IsTableau)
    (h : ∀ i k, (s.row i).count k = (t.row i).count k) : s = t := by
  have hw {u : Filling} (hu : u.IsTableau) {i : ℕ} (hi : i < u.length) :
      (u.row i).Pairwise (· ≤ ·) ∧ u.row i ≠ [] := by
    rw [Filling.row, List.getD_eq_getElem _ _ hi]
    exact ⟨hu.row_weak _ (List.getElem_mem hi), hu.row_ne _ (List.getElem_mem hi)⟩
  have hp (i : ℕ) : (s.row i).Perm (t.row i) := List.perm_iff_count.mpr (h i)
  have hlt (i : ℕ) : i < s.length ↔ i < t.length := by
    refine ⟨fun hi ↦ not_le.mp fun hn ↦ (hw hs hi).2 ?_, fun hi ↦ not_le.mp fun hn ↦
      (hw ht hi).2 ?_⟩
    · exact (row_eq_nil hn ▸ hp i).eq_nil
    · exact (row_eq_nil hn ▸ hp i).symm.eq_nil
  refine List.ext_getElem (eq_of_forall_lt_iff hlt) fun i hi hi' ↦ ?_
  simpa [Filling.row, hi, hi'] using (hp i).eq_of_pairwise' (hw hs hi).1 (hw ht hi').1

/-- The number of entries at most `j` in the first `i` rows. -/
private def prefixCount (t : Filling) (j i : ℕ) : ℕ :=
  ∑ r ∈ range i, (t.row r).countP (· ≤ j)

private theorem prefixCount_zero (j : ℕ) : prefixCount t j 0 = 0 := rfl

private theorem prefixCount_succ (j i : ℕ) :
    prefixCount t j (i + 1) = prefixCount t j i + (t.row i).countP (· ≤ j) :=
  sum_range_succ _ _

private theorem prefixCount_succ_left (j i : ℕ) : prefixCount t (j + 1) i =
    prefixCount t j i + ∑ r ∈ range i, (t.row r).count (j + 1) := by
  simp only [prefixCount, countP_le_succ, sum_add_distrib]

private theorem prefixCount_of_le (ht : t.IsTableau) {i j : ℕ} (h : i ≤ j) :
    prefixCount t j i = prefixCount t i i :=
  sum_congr rfl fun r hr ↦ by
    have := mem_range.mp hr
    rw [countP_row_eq_length ht this, countP_row_eq_length ht (this.trans_le h)]

private theorem realLabels_chart {j i : ℕ} (hj : j ≤ i) (hi : i ≤ n) :
    realLabels n t (Vertex.chart n j i hj hi) = prefixCount t j i := by
  simp only [realLabels, tableauLabels, prefixCount, Vertex.chart]
  norm_cast

/-! ### The hive -/

private theorem rhombusConcave_realLabels (ht : t.IsTableau) : RhombusConcave (realLabels n t) := by
  refine ⟨fun j i hj hi ↦ ?_, fun j i hj hi ↦ ?_, fun j i hj hi ↦ ?_⟩ <;>
    simp only [realLabels_chart] <;> norm_cast
  · have : (t.row i).countP (· ≤ j) ≤ (t.row i).countP (· ≤ j + 1) := by
      rw [countP_le_succ]; omega
    simp only [prefixCount_succ]
    omega
  · rw [prefixCount_succ_left (j + 1), prefixCount_succ_left j i]
    have := ht.lattice i j
    simp only [add_assoc, Nat.reduceAdd]
    omega
  · have := ht.column i j
    simp only [Nat.lt_succ_iff] at this
    simp only [prefixCount_succ]
    omega

private theorem boundaryMap_realLabels (ht : t.IsTableau) (hn : t.length ≤ n) :
    boundaryMap (realLabels n t) =
      realBoundary (shapeBoundary n t.boundary.left t.boundary.right t.boundary.output) := by
  refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
  · change realLabels n t (Vertex.chart n 0 (i + 1) (by omega) (by omega)) -
      realLabels n t (Vertex.chart n 0 i (by omega) (by omega)) = ((_ : ℤ) : ℝ)
    simp only [realLabels_chart, prefixCount_succ, countP_le_zero, shapeBoundary, ht.rowLen_left]
    simp
  · change realLabels n t (Vertex.chart n (i + 1) n (by omega) le_rfl) -
      realLabels n t (Vertex.chart n i n (by omega) le_rfl) = ((_ : ℤ) : ℝ)
    simp [realLabels_chart, prefixCount_succ_left, shapeBoundary, ht.rowLen_right,
      count_flatten hn]
  · change realLabels n t (Vertex.chart n (i + 1) (i + 1) le_rfl (by omega)) -
      realLabels n t (Vertex.chart n i i le_rfl (by omega)) = ((_ : ℤ) : ℝ)
    simp [realLabels_chart, prefixCount_succ, shapeBoundary, ht.rowLen_output,
      prefixCount_of_le ht (Nat.le_succ i), countP_row_eq_length ht (Nat.lt_succ_self i)]

/-- The labels of a tableau lie in the hive cone. -/
theorem realLabels_mem (ht : t.IsTableau) (hn : t.length ≤ n) :
    realLabels n t ∈ Cone.positiveHiveLabels n := by
  rw [Cone.mem_positiveHiveLabels_iff, boundaryMap_realLabels ht hn]
  exact ⟨by simp [realLabels_chart, prefixCount_zero], rhombusConcave_realLabels ht,
    fun i ↦ by simp [realBoundary, shapeBoundary], fun i ↦ by simp [realBoundary, shapeBoundary]⟩

/-- The rows on the sides of the triangle are the rows of the boundary of the tableau. -/
theorem labelRows_realLabels (ht : t.IsTableau) (hn : t.length ≤ n) (p : Role × Fin n) :
    labelRows (realLabels n t) p = (t.boundary.diagram p.1).rowLen p.2 := by
  have h := boundaryMap_realLabels ht hn
  obtain ⟨_ | _ | _, i⟩ := p
  · exact congrFun (congrArg (·.1) h) i
  · exact congrFun (congrArg (·.2.1) h) i
  · exact congrFun (congrArg (·.2.2) h) i

/-- The labels of a tableau form a hive with the boundary of the tableau. -/
theorem exists_hive_realLabels (ht : t.IsTableau) (hn : t.length ≤ n) :
    ∃ h : Hive n ℝ, h.val = realLabels n t ∧ Hive.boundary h =
      realBoundary (shapeBoundary n t.boundary.left t.boundary.right t.boundary.output) :=
  ⟨⟨_, by simp [realLabels_chart, prefixCount_zero], rhombusConcave_realLabels ht⟩, rfl,
    boundaryMap_realLabels ht hn⟩

/-- The labels are additive over the pieces. -/
theorem sum_realLabels_pieces (ht : t.IsTableau) (_hn : t.length ≤ n) :
    (t.pieces.map (realLabels n)).sum = realLabels n t := by
  have h (j i : ℕ) : prefixCount t j i = (t.pieces.map (prefixCount · j i)).sum := by
    induction i with
    | zero => simp [prefixCount_zero]
    | succ i ih =>
      simp only [prefixCount_succ, List.sum_map_add, ih]
      clear ih
      congr 1
      induction j with
      | zero => simp only [countP_le_zero, ht.count_row i]
      | succ j ih =>
        rw [countP_le_succ, ih, ht.count_row]
        simp only [countP_le_succ, List.sum_map_add]
  funext p
  have hp (U : Filling) : realLabels n U p = prefixCount U p.val.1 p.val.2 :=
    realLabels_chart p.property (Nat.le_of_lt_succ p.val.2.isLt)
  rw [hp, h, Nat.cast_list_sum, List.map_map]
  exact (map_list_sum (Pi.evalAddMonoidHom (fun _ : Vertex n ↦ ℝ) p) _).trans
    (by simp [hp, Function.comp_def])

/-- A tableau is determined by its labels. -/
theorem realLabels_injective {t' : Filling} (ht : t.IsTableau) (ht' : t'.IsTableau)
    (hn : t.length ≤ n) (hn' : t'.length ≤ n) (h : realLabels n t = realLabels n t') : t = t' := by
  have h₁ (j i : ℕ) (hj : j ≤ i) (hi : i ≤ n) : prefixCount t j i = prefixCount t' j i := by
    have := congrFun h (Vertex.chart n j i hj hi)
    rwa [realLabels_chart, realLabels_chart, Nat.cast_inj] at this
  have h₂ (j i : ℕ) (hi : i ≤ n) : prefixCount t j i = prefixCount t' j i := by
    rcases le_total j i with hj | hj
    · exact h₁ j i hj hi
    · rw [prefixCount_of_le ht hj, prefixCount_of_le ht' hj, h₁ i i le_rfl hi]
  have h₃ (i j : ℕ) : (t.row i).countP (· ≤ j) = (t'.row i).countP (· ≤ j) := by
    rcases lt_or_ge i n with hi | hi
    · have := h₂ j (i + 1) hi
      rwa [prefixCount_succ, prefixCount_succ, h₂ j i hi.le, Nat.add_left_cancel_iff] at this
    · rw [row_eq_nil (hn.trans hi), row_eq_nil (hn'.trans hi)]
  refine eq_of_count ht' ht fun i k ↦ ?_
  cases k with
  | zero => rw [← countP_le_zero, ← countP_le_zero, h₃]
  | succ k =>
    have := h₃ i (k + 1)
    rwa [countP_le_succ, countP_le_succ, h₃ i k, Nat.add_left_cancel_iff] at this

/-! ### The flux -/

private theorem flux_eq (f : Vertex n → ℝ) (p : Vertex n) :
    flux f p = net₂ f p.val.1 p.val.2 ∧ flux f p = net₃ f p.val.1 p.val.2 := by
  have h : flux f p = net₁ f p.val.1 p.val.2 :=
    LatticeDensities.vertexHalfEdgeWeight_flux (LatticeDensities.supported_fromLabels f) p .vertical
  have hb := balanced f p.property (Nat.le_of_lt_succ p.val.2.isLt)
  exact ⟨h.trans hb.1, h.trans (hb.1.trans hb.2)⟩

private theorem diagonalDensity_realLabels (ht : t.IsTableau) (hn : t.length ≤ n) (j i : ℕ) :
    diagonalDensity (realLabels n t) j i = (t.row i).count (j + 1) := by
  have h₀ (h : i < j) : (t.row i).count (j + 1) = 0 :=
    List.count_eq_zero.mpr fun hk ↦ by have := le_of_mem_row ht hk; omega
  unfold diagonalDensity
  split_ifs with h hj
  · subst hj
    rw [valueAt_chart _ le_rfl h.2, valueAt_chart _ (Nat.le_succ j) h.2, realLabels_chart,
      realLabels_chart, prefixCount_succ_left, sum_range_succ, sum_count_eq_zero ht (by omega)]
    simp
  · unfold diagonalSlack
    rw [valueAt_chart _ h.1 h.2.le, valueAt_chart _ (by omega) h.2,
      valueAt_chart _ (by omega) h.2.le, valueAt_chart _ (by omega) h.2]
    simp only [realLabels_chart, prefixCount_succ, countP_le_succ]
    push_cast
    ring
  · rcases not_and_or.mp h with h | h
    · rw [h₀ (not_le.mp h), Nat.cast_zero]
    · rw [row_eq_nil (hn.trans (not_lt.mp h)), List.count_nil, Nat.cast_zero]

/-- At the lattice points away from the first side, the flux is the difference of two numbers of
entries. -/
private theorem flux_realLabels (ht : t.IsTableau) (hn : t.length ≤ n) {p : Vertex n}
    (hp : 0 < p.val.1.val) : flux (realLabels n t) p =
      (t.row (p.val.2 - 1)).count (p.val.1 : ℕ) - (t.row p.val.2).count (p.val.1 + 1 : ℕ) := by
  rw [(flux_eq _ p).2, net₃, diagonalDensity_realLabels ht hn, diagonalDensity_realLabels ht hn,
    ite_eq_left hp, ite_eq_right hp.ne', add_zero, Nat.sub_add_cancel hp]

private theorem sum_range_sub_pred (h : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ range (k + 1), (h j - if 0 < j then h (j - 1) else 0) = h k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; simp

private theorem sum_flux (f : Vertex n → ℝ) : ∑ p, flux f p = outputPart f 1 := by
  have h : ∑ p, flux f p = ∑ i ∈ range (n + 1), ∑ j ∈ range (i + 1), net₂ f j i := by
    rw [sum_sigma']
    refine sum_nbij (fun p ↦ ⟨p.val.2, p.val.1⟩) (fun p _ ↦ ?_) (fun p _ q _ h ↦ ?_) ?_
      fun p _ ↦ (flux_eq f p).1
    · simp [Nat.le_of_lt_succ p.val.2.isLt, show (p.val.1 : ℕ) ≤ p.val.2 from p.property]
    · simp only [Sigma.mk.injEq, heq_eq_eq, Fin.val_inj] at h
      exact Subtype.ext (Prod.ext h.2 h.1)
    · rintro ⟨i, j⟩ h
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_range, Nat.lt_succ_iff] at h
      exact ⟨Vertex.chart n j i h.2 h.1, mem_univ _, rfl⟩
  have hrow (i : ℕ) : ∑ j ∈ range (i + 1), net₂ f j i = diagonalRay f i := by
    simp only [net₂, add_sub_right_comm, sum_add_distrib]
    rw [sum_range_sub_pred (horizontalDensity f · i), sum_ite_eq' (range (i + 1)) i]
    simp [horizontalDensity]
  simp only [h, hrow, sum_range_succ', diagonalRay, Nat.succ_ne_zero, ite_false, ite_true, add_zero]
  rw [sum_range_sub' (fun i ↦ outputPart f (i + 1))]
  simp [outputPart]

/-- The sum of the flux at the lattice points is the number of columns of the tableau. -/
theorem sum_flux_realLabels (ht : t.IsTableau) (hn : t.length ≤ n) :
    ∑ p, flux (realLabels n t) p = t.boundary.output.rowLen 0 := by
  rw [sum_flux, outputPart]
  split_ifs with h
  · rw [valueAt_chart _ le_rfl h.2, valueAt_chart _ le_rfl (Nat.zero_le n), realLabels_chart,
      realLabels_chart, ht.rowLen_output, ← countP_row_eq_length ht Nat.zero_lt_one]
    simp [prefixCount]
  · rw [ht.rowLen_output, row_eq_nil (by omega)]
    simp

/-- The number of pieces is bounded below by counting the edges. -/
theorem le_length_pieces (ht : t.IsTableau) (hn : t.length ≤ n) :
    ∑ p, (flux (realLabels n t) p - max (-flux (realLabels n t) p) 0) ≤ t.pieces.length := by
  set U := {x ∈ t.cells.toFinset | 2 ≤ t.entry x ∧ t.Unjoined x} with hU
  let V (p : Vertex n) := {x ∈ U | x.1 = (p.val.2 : ℕ) ∧ t.entry x = p.val.1 + 1}
  have hV (p : Vertex n) : (#(V p) : ℝ) ≤ max (-flux (realLabels n t) p) 0 := by
    have hp : (p.val.1 : ℕ) ≤ p.val.2 := p.property
    rcases Nat.eq_zero_or_pos p.val.1 with h₀ | h₀
    · have : V p = ∅ := filter_eq_empty_iff.mpr fun x hx h ↦ by
        have := (mem_filter.mp hx).2.1
        omega
      simp [this]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h₀
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le' (h₀.trans_le hp)
      have h : #(V p) ≤ (t.row (i + 1)).count (k + 2) - (t.row i).count (k + 1) := by
        refine (card_le_card fun x hx ↦ ?_).trans (Filling.card_unjoined_le ht i k)
        simp only [V, hU, mem_filter] at hx ⊢
        exact ⟨hx.1.1, by omega, hx.1.2.2⟩
      rw [flux_realLabels ht hn h₀, hk, hi, Nat.add_sub_cancel, neg_sub]
      refine (Nat.cast_le.mpr h).trans ?_
      rcases le_total ((t.row (i + 1)).count (k + 2)) ((t.row i).count (k + 1)) with h | h
      · simp [Nat.sub_eq_zero_of_le h]
      · rw [Nat.cast_sub h]
        exact le_max_left _ _
  have hcard : (#U : ℝ) ≤ ∑ p, max (-flux (realLabels n t) p) 0 := by
    have h : U ⊆ univ.biUnion V := fun x hx ↦ by
      obtain ⟨hc, h₂, -⟩ := mem_filter.mp hx
      have hc := List.mem_toFinset.mp hc
      have hle := le_of_mem_row ht (Filling.entry_mem_row hc)
      have hlt := Filling.fst_lt_length hc
      refine mem_biUnion.mpr ⟨Vertex.chart n (t.entry x - 1) x.1 (by omega) (by omega),
        mem_univ _, mem_filter.mpr ⟨hx, rfl, ?_⟩⟩
      simp only [Vertex.chart]
      omega
    calc (#U : ℝ) ≤ ∑ p, (#(V p) : ℝ) := by exact_mod_cast (card_le_card h).trans card_biUnion_le
      _ ≤ _ := sum_le_sum fun p _ ↦ hV p
  have h : ((t.row 0).length : ℝ) ≤ t.pieces.length + #U := by
    rw [Filling.pieces, List.length_map]
    exact_mod_cast ht.length_row_le
  rw [sum_sub_distrib, sum_flux_realLabels ht hn, ht.rowLen_output]
  linarith

end QtSelection.ContentRule
