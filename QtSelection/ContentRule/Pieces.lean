import QtSelection.LR.Hive.Semigroup
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The pieces of a Littlewood–Richardson tableau

The tableau of a triple `(λ, μ, ν)` is the filling of `ν` by a Littlewood–Richardson tableau of
shape `ν / λ` and weight `μ`, with zeros on `λ`. Its cells are joined by edges of two kinds. The
pieces are the fillings by the connected components of this graph, where the gaps in the rows are
closed. All these definitions can be evaluated.

We prove that every union of components of a tableau is again a tableau, and that its boundary is
the rowwise sum of the boundaries of the components. In particular, the boundary of a tableau is
the rowwise sum of the boundaries of its pieces. If the boundary of the tableau has
Littlewood–Richardson coefficient one, then so has the boundary of every union of components.

Rows and columns are counted from zero, and the positive entries are `1, 2, …`.
-/

namespace QtSelection.ContentRule

/-- A filling is the list of its rows, from top to bottom. -/
abbrev Filling := List (List ℕ)

namespace Filling

/-! ### Edges, components and pieces -/

section Definitions

variable {α : Type*} [DecidableEq α]

/-- The entries of a row, which is empty below the last row. -/
def row (t : Filling) (i : ℕ) : List ℕ := t.getD i []

/-- The entry of a cell, which consists of a row and a column. -/
def entry (t : Filling) (c : ℕ × ℕ) : ℕ := (t.row c.1).getD c.2 0

/-- The cells, row by row from the top, and from left to right in each row. -/
def cells (t : Filling) : List (ℕ × ℕ) :=
  (List.range t.length).flatMap fun i ↦ (List.range (t.row i).length).map (Prod.mk i)

/-- Visit the elements of the first list in order. Join each one to the first allowed element of
the second list that is still available, and remove this element from the second list. -/
def join (r : α → α → Prop) [DecidableRel r] : List α → List α → List (α × α)
  | [], _ => []
  | x :: xs, free => match free.find? (r x ·) with
    | none => join r xs free
    | some y => (x, y) :: join r xs (free.erase y)

/-- An edge of the first kind may join `x` to a cell `y` of the preceding row with a smaller entry,
or with the entry zero if the entry of `x` is zero. -/
def RuleA (t : Filling) (x y : ℕ × ℕ) : Prop := y.1 + 1 = x.1 ∧ t.entry y < max 1 (t.entry x)

/-- An edge of the second kind may join an entry `k ≥ 2` to an entry `k - 1` of an earlier row. -/
def RuleB (t : Filling) (x y : ℕ × ℕ) : Prop :=
  2 ≤ t.entry x ∧ t.entry y + 1 = t.entry x ∧ y.1 < x.1

/-- The order in which the cells are visited. -/
def Before (x y : ℕ × ℕ) : Prop := x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2

instance (t : Filling) : DecidableRel t.RuleA := fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

instance (t : Filling) : DecidableRel t.RuleB := fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- The edges of the first kind, with the lower end first. The available cells are listed from the
last row up and from right to left. Since the entries increase along the rows, the first allowed
cell has the largest allowed entry and is the rightmost available cell with this entry. -/
def edgesA (t : Filling) : List ((ℕ × ℕ) × (ℕ × ℕ)) := join t.RuleA t.cells t.cells.reverse

/-- The edges of the second kind, with the lower end first. The first allowed cell is the rightmost
one in the nearest earlier row. -/
def edgesB (t : Filling) : List ((ℕ × ℕ) × (ℕ × ℕ)) := join t.RuleB t.cells t.cells.reverse

/-- The edges of both kinds. -/
def edges (t : Filling) : List ((ℕ × ℕ) × (ℕ × ℕ)) := t.edgesA ++ t.edgesB

/-- The graph on the cells of a filling. -/
def graph (t : Filling) : SimpleGraph {c // c ∈ t.cells} :=
  .fromRel fun x y ↦ (x.1, y.1) ∈ t.edges

/-- The connected components of the graph with the given vertices and edges. Every edge unites the
blocks that contain its ends. -/
def blocks (vs : List α) : List (α × α) → List (List α)
  | [] => vs.map ([·])
  | e :: es => ((blocks vs es).filter fun b ↦ e.1 ∈ b ∨ e.2 ∈ b).flatten ::
      (blocks vs es).filter fun b ↦ ¬(e.1 ∈ b ∨ e.2 ∈ b)

/-- The connected components of the graph on the cells. -/
def components (t : Filling) : List (List (ℕ × ℕ)) := blocks t.cells t.edges

/-- The entries of the cells of row `i` with the property `p`, without gaps. -/
def restrictRow (t : Filling) (p : ℕ × ℕ → Prop) [DecidablePred p] (i : ℕ) : List ℕ :=
  ((List.range (t.row i).length).filter fun j ↦ p (i, j)).map fun j ↦ t.entry (i, j)

/-- The filling by the cells with the property `p`, where the gaps in the rows are closed to the
left. -/
def restrict (t : Filling) (p : ℕ × ℕ → Prop) [DecidablePred p] : Filling :=
  ((List.range t.length).map (t.restrictRow p)).filter (· ≠ [])

/-- The pieces of a filling, listed with repetitions. -/
def pieces (t : Filling) : List Filling := t.components.map fun C ↦ t.restrict (· ∈ C)

/-- A set of cells is a union of components if no edge leaves it. -/
def IsUnion (t : Filling) (p : ℕ × ℕ → Prop) : Prop := ∀ e ∈ t.edges, p e.1 ↔ p e.2

end Definitions

/-! ### The components -/

section Join

variable {α : Type*} [DecidableEq α] {r : α → α → Prop} [DecidableRel r]

private theorem of_mem_join {xs free : List α} {x y : α} (h : (x, y) ∈ join r xs free) :
    x ∈ xs ∧ y ∈ free ∧ r x y := by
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

private theorem join_injective {xs free : List α} (hf : free.Nodup) {x x' y : α}
    (h : (x, y) ∈ join r xs free) (h' : (x', y) ∈ join r xs free) : x = x' := by
  induction xs generalizing free with
  | nil => simp [join] at h
  | cons z xs ih =>
    unfold join at h h'
    cases hw : free.find? (r z ·) with
    | none =>
      simp only [hw] at h h'
      exact ih hf h h'
    | some w =>
      simp only [hw] at h h'
      have key {u : α} (hu : (u, w) ∈ join r xs (free.erase w)) : False :=
        hf.not_mem_erase (of_mem_join hu).2.1
      rcases List.mem_cons.mp h with h | h <;> rcases List.mem_cons.mp h' with h' | h'
      · rw [(Prod.mk.inj h).1, (Prod.mk.inj h').1]
      · exact (key ((Prod.mk.inj h).2 ▸ h')).elim
      · exact (key ((Prod.mk.inj h').2 ▸ h)).elim
      · exact ih (hf.erase _) h h'

/-- If the elements `p` contain `x` and all earlier elements that compete with `x`, and there are
at least as many elements allowed for `x`, then `x` is joined. -/
private theorem exists_mem_join {lt : α → α → Prop} {xs free : List α} (hxs : xs.Pairwise lt)
    {x : α} (hx : x ∈ xs) {p : α → Prop} [DecidablePred p] (hpx : p x)
    (hp : ∀ x' y, lt x' x → r x y → r x' y → p x')
    (h : xs.countP p ≤ free.countP (r x ·)) : ∃ y, (x, y) ∈ join r xs free := by
  induction xs generalizing free with
  | nil => simp at hx
  | cons z xs ih =>
    obtain ⟨hz, hxs⟩ := List.pairwise_cons.mp hxs
    rw [List.countP_cons] at h
    unfold join
    by_cases hxz : x = z
    · subst hxz
      obtain ⟨y, hy, hxy⟩ := List.countP_pos_iff.mp
        ((by simp [hpx] : 0 < xs.countP p + if p x then 1 else 0).trans_le (by simpa using h))
      split
      · next hn => exact (List.find?_eq_none.mp hn y hy hxy).elim
      · next w _ => exact ⟨w, List.mem_cons_self⟩
    · have hx := (List.mem_cons.mp hx).resolve_left hxz
      split
      · exact ih hxs hx (by omega)
      · next w hw =>
        have hzw : r z w := by simpa using List.find?_some hw
        obtain ⟨y, hy⟩ := ih (free := free.erase w) hxs hx (by
          rw [List.countP_erase]
          have := hp z w (hz x hx)
          split_ifs with hc
          · have : p z := hp z w (hz x hx) (by simpa using hc.2) hzw
            simp only [this, decide_true, ite_true] at h
            omega
          · omega)
        exact ⟨y, List.mem_cons_of_mem _ hy⟩

/-- Every element is joined to the first allowed element that is still available. -/
private theorem join_first {lt lt' : α → α → Prop} {xs free : List α}
    (hxs : xs.Pairwise lt) (hf : free.Pairwise lt') {x y y' : α} (h : (x, y) ∈ join r xs free)
    (hy' : y' ∈ free) (hr : r x y') (hu : ∀ x', lt x' x → (x', y') ∉ join r xs free) :
    y' = y ∨ lt' y y' := by
  induction xs generalizing free with
  | nil => simp [join] at h
  | cons z xs ih =>
    obtain ⟨hz, hxs⟩ := List.pairwise_cons.mp hxs
    have hx {free} (h : (x, y) ∈ join r xs free) : lt z x := hz x (of_mem_join h).1
    unfold join at h hu
    cases hw : free.find? (r z ·) with
    | none =>
      simp only [hw] at h hu
      exact ih hxs hf h hy' hu
    | some w =>
      simp only [hw] at h hu
      rcases List.mem_cons.mp h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        obtain ⟨-, as, bs, rfl, has⟩ := List.find?_eq_some_iff_append.mp hw
        rcases List.mem_append.mp hy' with hy' | hy'
        · simpa [hr] using has y' hy'
        · exact (List.mem_cons.mp hy').imp_right
            ((List.pairwise_cons.mp (List.pairwise_append.mp hf).2.1).1 y')
      · have hne : y' ≠ w := fun he ↦ hu z (hx h) (he ▸ List.mem_cons_self)
        exact ih hxs (hf.sublist List.erase_sublist) h ((List.mem_erase_of_ne hne).mpr hy')
          fun x' hx' h' ↦ hu x' hx' (List.mem_cons_of_mem _ h')

end Join

section Blocks

variable {α : Type*} [DecidableEq α] {vs : List α} {es : List (α × α)}

private theorem flatten_blocks_perm : (blocks vs es).flatten.Perm vs := by
  induction es with
  | nil => simp [blocks, ← List.flatMap_def]
  | cons e es ih =>
    refine List.Perm.trans ?_ ih
    simpa [blocks] using
      (List.filter_append_perm (fun b ↦ decide (e.1 ∈ b ∨ e.2 ∈ b)) (blocks vs es)).flatten

private theorem mem_blocks_iff (hes : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs) {e : α × α} (he : e ∈ es)
    {b : List α} (hb : b ∈ blocks vs es) : e.1 ∈ b ↔ e.2 ∈ b := by
  induction es generalizing b with
  | nil => simp at he
  | cons d es ih =>
    have hes' := fun e he ↦ hes e (List.mem_cons_of_mem _ he)
    rcases List.mem_cons.mp hb with rfl | hb
    · simp only [List.mem_flatten, List.mem_filter, decide_eq_true_eq]
      rcases List.mem_cons.mp he with rfl | he
      · have key {x} (hx : x ∈ vs) : ∃ b ∈ blocks vs es, x ∈ b :=
          List.mem_flatten.mp (flatten_blocks_perm.mem_iff.mpr hx)
        obtain ⟨b, hb, h₁⟩ := key (hes _ List.mem_cons_self).1
        obtain ⟨c, hc, h₂⟩ := key (hes _ List.mem_cons_self).2
        exact ⟨fun _ ↦ ⟨c, ⟨hc, .inr h₂⟩, h₂⟩, fun _ ↦ ⟨b, ⟨hb, .inl h₁⟩, h₁⟩⟩
      · exact exists_congr fun b ↦ and_congr_right fun h ↦ ih hes' he h.1
    · have hb := List.mem_filter.mp hb
      rcases List.mem_cons.mp he with rfl | he
      · have := not_or.mp (of_decide_eq_true hb.2)
        simp [this]
      · exact ih hes' he hb.1

private theorem blocks_connected {R : α → α → Prop} (hr : ∀ x ∈ vs, R x x)
    (hs : ∀ {x y}, R x y → R y x) (ht : ∀ {x y z}, R x y → R y z → R x z)
    (he : ∀ e ∈ es, R e.1 e.2) {b : List α} (hb : b ∈ blocks vs es) {x y : α} (hx : x ∈ b)
    (hy : y ∈ b) : R x y := by
  induction es generalizing b x y with
  | nil =>
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb
    rw [List.mem_singleton.mp hx, List.mem_singleton.mp hy]
    exact hr z hz
  | cons d es ih =>
    have ih := @ih fun e h ↦ he e (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp hb with rfl | hb
    · simp only [List.mem_flatten, List.mem_filter, decide_eq_true_eq] at hx hy
      have key {x b} (hb : b ∈ blocks vs es) (hd : d.1 ∈ b ∨ d.2 ∈ b) (hx : x ∈ b) : R x d.1 :=
        hd.elim (ih hb hx) fun h ↦ ht (ih hb hx h) (hs (he d List.mem_cons_self))
      obtain ⟨b, hb, hx⟩ := hx
      obtain ⟨c, hc, hy⟩ := hy
      exact ht (key hb.1 hb.2 hx) (hs (key hc.1 hc.2 hy))
    · exact ih (List.mem_filter.mp hb).1 hx hy

private theorem nil_notMem_blocks (hes : ∀ e ∈ es, e.1 ∈ vs) : [] ∉ blocks vs es := by
  induction es with
  | nil => simp [blocks]
  | cons e es ih =>
    have ih := ih fun e he ↦ hes e (List.mem_cons_of_mem _ he)
    obtain ⟨b, hb, h⟩ := List.mem_flatten.mp
      ((flatten_blocks_perm (es := es)).mem_iff.mpr (hes e List.mem_cons_self))
    intro hn
    rcases List.mem_cons.mp hn with hn | hn
    · have : e.1 ∈ ((blocks vs es).filter fun b ↦ e.1 ∈ b ∨ e.2 ∈ b).flatten :=
        List.mem_flatten.mpr ⟨b, List.mem_filter.mpr ⟨hb, by simp [h]⟩, h⟩
      exact List.not_mem_nil (hn ▸ this)
    · exact ih (List.mem_filter.mp hn).1

end Blocks

section Components

variable {t : Filling}

theorem mem_cells {c : ℕ × ℕ} : c ∈ t.cells ↔ c.2 < (t.row c.1).length := by
  obtain ⟨i, j⟩ := c
  have : j < (t.row i).length → i < t.length := fun h ↦ by
    by_contra hi
    simp [row, List.getElem?_eq_none (not_lt.mp hi)] at h
  simpa [cells] using this

theorem nodup_cells : t.cells.Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ ↦ List.nodup_range.map (Prod.mk_right_injective i),
    List.nodup_range.imp fun {i j} hij ↦ ?_⟩
  simp only [Function.onFun, List.disjoint_left, List.mem_map]
  rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩
  exact hij (Prod.mk.inj h).1.symm

private theorem edges_mem_cells {e : (ℕ × ℕ) × (ℕ × ℕ)} (he : e ∈ t.edges) :
    e.1 ∈ t.cells ∧ e.2 ∈ t.cells := by
  rcases List.mem_append.mp he with he | he <;> have h := of_mem_join he <;>
    exact ⟨h.1, List.mem_reverse.mp h.2.1⟩

private theorem reachable_of_mem_edges {e : (ℕ × ℕ) × (ℕ × ℕ)} (he : e ∈ t.edges) :
    t.graph.Reachable ⟨e.1, (edges_mem_cells he).1⟩ ⟨e.2, (edges_mem_cells he).2⟩ := by
  by_cases h : e.1 = e.2
  · simp only [h]
    exact .rfl
  · exact ((SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨fun h' ↦ h (congrArg Subtype.val h'), .inl he⟩).reachable

/-- Every cell lies in exactly one component. -/
theorem flatten_components_perm (t : Filling) : t.components.flatten.Perm t.cells :=
  flatten_blocks_perm

/-- The components are not empty. -/
theorem nil_notMem_components (t : Filling) : [] ∉ t.components :=
  nil_notMem_blocks fun _ he ↦ (edges_mem_cells he).1

/-- Every component is a union of components. -/
theorem isUnion_of_mem_components {C : List (ℕ × ℕ)} (hC : C ∈ t.components) : t.IsUnion (· ∈ C) :=
  fun _ he ↦ mem_blocks_iff (fun _ ↦ edges_mem_cells) he hC

/-- Two cells are connected in the graph if and only if they lie in a common component. -/
theorem reachable_iff {x y : {c // c ∈ t.cells}} :
    t.graph.Reachable x y ↔ ∃ C ∈ t.components, x.1 ∈ C ∧ y.1 ∈ C := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | @nil u =>
      obtain ⟨C, hC, h⟩ := List.mem_flatten.mp (t.flatten_components_perm.mem_iff.mpr u.2)
      exact ⟨C, hC, h, h⟩
    | cons h _ ih =>
      obtain ⟨C, hC, h₁, h₂⟩ := ih
      refine ⟨C, hC, ?_, h₂⟩
      rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with h | h
      · exact (isUnion_of_mem_components hC _ h).mpr h₁
      · exact (isUnion_of_mem_components hC _ h).mp h₁
  · rintro ⟨C, hC, hx, hy⟩
    obtain ⟨_, _, h⟩ := blocks_connected (vs := t.cells) (es := t.edges)
      (R := fun x y ↦ ∃ hx hy, t.graph.Reachable ⟨x, hx⟩ ⟨y, hy⟩) (fun x hx ↦ ⟨hx, hx, .rfl⟩)
      (fun ⟨hx, hy, h⟩ ↦ ⟨hy, hx, h.symm⟩) (fun ⟨hx, _, h⟩ ⟨_, hz, h'⟩ ↦ ⟨hx, hz, h.trans h'⟩)
      (fun _ he ↦ ⟨_, _, reachable_of_mem_edges he⟩) hC hx hy
    exact h

/-- A set of cells is a union of components as defined above if and only if it consists of the
cells of a set of connected components of the graph. -/
theorem isUnion_iff {p : ℕ × ℕ → Prop} : t.IsUnion p ↔
    ∃ s : Set t.graph.ConnectedComponent, ∀ c, p c.1 ↔ t.graph.connectedComponentMk c ∈ s := by
  constructor
  · intro h
    refine ⟨t.graph.connectedComponentMk '' {c | p c.1}, fun c ↦ ⟨fun hc ↦ ⟨c, hc, rfl⟩, ?_⟩⟩
    rintro ⟨d, hd, hdc⟩
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.eq.mp hdc
    induction w with
    | nil => exact hd
    | cons ha w ih =>
      refine ih ?_ (SimpleGraph.ConnectedComponent.eq.mpr ⟨w⟩)
      rcases ((SimpleGraph.fromRel_adj _ _ _).mp ha).2 with ha | ha
      · exact (h _ ha).mp hd
      · exact (h _ ha).mpr hd
  · rintro ⟨s, hs⟩ e he
    rw [hs ⟨e.1, (edges_mem_cells he).1⟩, hs ⟨e.2, (edges_mem_cells he).2⟩,
      SimpleGraph.ConnectedComponent.eq.mpr (reachable_of_mem_edges he)]

end Components

/-! ### Unions of components -/

section Tableaux

open Finset

/-- A filling is a Littlewood–Richardson tableau with zeros in the inner partition. The conditions
on the columns and the lattice word condition are stated as inequalities between numbers of entries
in the rows. -/
structure IsTableau (t : Filling) : Prop where
  /-- There are no empty rows. -/
  row_ne : ∀ r ∈ t, r ≠ []
  /-- The entries increase weakly along the rows. -/
  row_weak : ∀ r ∈ t, r.Pairwise (· ≤ ·)
  /-- The zeros form the diagram of a partition. -/
  zeros : ∀ i, (t.row (i + 1)).count 0 ≤ (t.row i).count 0
  /-- The positive entries increase strictly down the columns. -/
  column : ∀ i k, (t.row (i + 1)).countP (· ≤ k + 1) ≤ (t.row i).countP (· < k + 1)
  /-- The positive entries satisfy the lattice word condition. -/
  lattice : ∀ i k, ∑ r ∈ range (i + 1), (t.row r).count (k + 2) ≤
    ∑ r ∈ range i, (t.row r).count (k + 1)

variable {t : Filling}

private theorem countP_eq_card {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    (P : α → Bool) : l.countP P = #{x ∈ l.toFinset | P x} := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hl.filter _),
    List.toFinset_filter]

private theorem countP_restrictRow (p : ℕ × ℕ → Prop) [DecidablePred p] (P : ℕ → Bool) (i : ℕ) :
    (t.restrictRow p i).countP P = #{c ∈ t.cells.toFinset | c.1 = i ∧ p c ∧ P (t.entry c)} := by
  have h : (t.restrictRow p i).countP P = ((List.range (t.row i).length).map (Prod.mk i)).countP
      fun c ↦ p c ∧ P (t.entry c) := by
    simp only [restrictRow, List.countP_map, List.countP_filter]
    refine List.countP_congr fun j _ ↦ ?_
    simp [and_comm]
  rw [h, countP_eq_card (List.nodup_range.map (Prod.mk_right_injective i))]
  congr 1
  ext ⟨i', j⟩
  simp only [mem_filter, List.mem_toFinset, List.mem_map, List.mem_range, Prod.mk.injEq,
    mem_cells, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨_, hj, rfl, rfl⟩, hP⟩
    exact ⟨hj, rfl, hP⟩
  · rintro ⟨hj, rfl, hP⟩
    exact ⟨⟨j, hj, rfl, rfl⟩, hP⟩

private theorem sum_countP_restrictRow (p : ℕ × ℕ → Prop) [DecidablePred p] (P : ℕ → Bool)
    (x : ℕ) : ∑ r ∈ range x, (t.restrictRow p r).countP P =
      #{c ∈ t.cells.toFinset | c.1 < x ∧ p c ∧ P (t.entry c)} := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := range x) (by simp +contextual [Set.MapsTo])]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [countP_restrictRow, filter_filter]
  congr 1
  refine filter_congr fun c _ ↦ ⟨fun h ↦ ⟨⟨?_, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩
  exact h.1 ▸ mem_range.mp hr

private theorem restrictRow_of_forall {p : ℕ × ℕ → Prop} [DecidablePred p]
    (hp : ∀ c ∈ t.cells, p c) (i : ℕ) : t.restrictRow p i = t.row i := by
  rw [restrictRow, List.filter_eq_self.mpr fun j hj ↦ by
    simpa using hp (i, j) (mem_cells.mpr (List.mem_range.mp hj))]
  refine List.ext_getElem (by simp) fun j h _ ↦ ?_
  simp [entry, List.getElem?_eq_getElem (show j < (t.row i).length by simpa using h)]

private theorem countP_row (P : ℕ → Bool) (i : ℕ) :
    (t.row i).countP P = t.cells.countP fun c ↦ c.1 = i ∧ P (t.entry c) := by
  rw [← restrictRow_of_forall (p := fun _ ↦ True) (fun _ _ ↦ trivial), countP_restrictRow,
    countP_eq_card nodup_cells]
  simp

private theorem sum_countP_row (P : ℕ → Bool) (x : ℕ) :
    ∑ r ∈ range x, (t.row r).countP P =
      t.cells.countP fun c ↦ c.1 < x ∧ P (t.entry c) := by
  simp_rw [← restrictRow_of_forall (t := t) (p := fun _ ↦ True) (fun _ _ ↦ trivial),
    sum_countP_restrictRow, countP_eq_card nodup_cells]
  simp

private theorem pairwise_cells : t.cells.Pairwise Before := by
  refine List.pairwise_flatMap.mpr ⟨fun i _ ↦ ?_, List.pairwise_lt_range.imp fun {i j} hij ↦ ?_⟩
  · exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h ↦ .inr ⟨rfl, h⟩)
  · simp only [List.mem_map]
    rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩
    exact .inl hij

private theorem pairwise_row (ht : t.IsTableau) (i : ℕ) : (t.row i).Pairwise (· ≤ ·) := by
  by_cases hi : i < t.length
  · rw [row, List.getD_eq_getElem _ _ hi]
    exact ht.row_weak _ (List.getElem_mem hi)
  · simp [row, List.getElem?_eq_none (not_lt.mp hi)]

private theorem entry_le_entry (ht : t.IsTableau) {i j j' : ℕ} (h : j ≤ j')
    (hj : (i, j') ∈ t.cells) : t.entry (i, j) ≤ t.entry (i, j') := by
  have hj := mem_cells.mp hj
  rcases h.eq_or_lt with rfl | h
  · rfl
  · simpa [entry, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (h.trans hj)] using
      List.pairwise_iff_getElem.mp (pairwise_row ht i) j j' (h.trans hj) hj h

/-- In a tableau, every cell below the first row is the lower end of an edge of the first kind. -/
theorem IsTableau.exists_edgeA (ht : t.IsTableau) {x : ℕ × ℕ} (hx : x ∈ t.cells)
    (h : 0 < x.1) : ∃ y, (x, y) ∈ t.edgesA := by
  obtain ⟨_ | i, j⟩ := x
  · simp at h
  refine exists_mem_join pairwise_cells hx (p := fun c ↦ c.1 = i + 1 ∧
    decide (t.entry c ≤ t.entry (i + 1, j)) = true) (by simp) ?_ ?_
  · rintro ⟨i', j'⟩ y hlt ⟨h₁, _⟩ ⟨h₂, _⟩
    obtain rfl : i' = i + 1 := by simp only at h₁ h₂; omega
    exact ⟨rfl, decide_eq_true (entry_le_entry ht (by simp [Before] at hlt; omega) hx)⟩
  · rw [← countP_row (fun k ↦ k ≤ t.entry (i + 1, j)), List.countP_reverse]
    have hr : t.cells.countP (fun c ↦ t.RuleA (i + 1, j) c) =
        (t.row i).countP fun k ↦ k < max 1 (t.entry (i + 1, j)) := by
      rw [countP_row]
      exact List.countP_congr fun c _ ↦ by simp [RuleA]
    rw [hr]
    cases hk : t.entry (i + 1, j) with
    | zero =>
      have := ht.zeros i
      simp only [List.count_eq_countP] at this
      refine le_of_eq_of_le ?_ (this.trans_eq ?_) <;>
        exact List.countP_congr fun l _ ↦ by simp
    | succ k => simpa using ht.column i k

/-- In a tableau, every entry `k ≥ 2` is the lower end of an edge of the second kind. -/
theorem IsTableau.exists_edgeB (ht : t.IsTableau) {x : ℕ × ℕ} (hx : x ∈ t.cells)
    (h : 2 ≤ t.entry x) : ∃ y, (x, y) ∈ t.edgesB := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h
  refine exists_mem_join pairwise_cells hx (p := fun c ↦ c.1 < x.1 + 1 ∧
    (t.entry c == k + 2) = true) (by simp [hk]) ?_ ?_
  · rintro c y hlt ⟨_, h₁, _⟩ ⟨_, h₂, _⟩
    unfold Before at hlt
    exact ⟨by omega, by simp; omega⟩
  · rw [← sum_countP_row (· == k + 2), List.countP_reverse]
    refine (ht.lattice x.1 k).trans (le_of_eq ?_)
    simp only [List.count_eq_countP]
    rw [sum_countP_row (· == k + 1)]
    refine List.countP_congr fun c _ ↦ ?_
    simp [RuleB, hk]
    omega

/-- A cell is the upper end of at most one edge of the first kind. -/
theorem edgesA_injective {x x' y : ℕ × ℕ} (h : (x, y) ∈ t.edgesA) (h' : (x', y) ∈ t.edgesA) :
    x = x' :=
  join_injective (List.nodup_reverse.mpr nodup_cells) h h'

/-- A cell is the upper end of at most one edge of the second kind. -/
theorem edgesB_injective {x x' y : ℕ × ℕ} (h : (x, y) ∈ t.edgesB) (h' : (x', y) ∈ t.edgesB) :
    x = x' :=
  join_injective (List.nodup_reverse.mpr nodup_cells) h h'

/-- An edge of the first kind goes to the largest available entry that is allowed, and among equal
entries to the rightmost one. -/
theorem IsTableau.edgesA_largest (ht : t.IsTableau) {x y y' : ℕ × ℕ} (h : (x, y) ∈ t.edgesA)
    (hy' : y' ∈ t.cells) (hr : t.RuleA x y') (hu : ∀ x', Before x' x → (x', y') ∉ t.edgesA) :
    y' = y ∨ t.entry y' < t.entry y ∨ t.entry y' = t.entry y ∧ y'.2 < y.2 := by
  obtain ⟨-, hy, hr'⟩ := of_mem_join h
  refine (join_first pairwise_cells (List.pairwise_reverse.mpr pairwise_cells) h
    (List.mem_reverse.mpr hy') hr hu).imp_right fun hb ↦ ?_
  obtain ⟨i, j⟩ := y
  obtain ⟨i', j'⟩ := y'
  obtain rfl : i = i' := by have := hr.1; have := hr'.1; simp only at *; omega
  have hj : j' < j := by simpa [Before] using hb
  exact (entry_le_entry ht hj.le (List.mem_reverse.mp hy)).lt_or_eq.imp_right (⟨·, hj⟩)

/-- An edge of the second kind goes to the nearest earlier row with an available entry that is
allowed, and there to the rightmost one. -/
theorem edgesB_nearest {x y y' : ℕ × ℕ} (h : (x, y) ∈ t.edgesB) (hy' : y' ∈ t.cells)
    (hr : t.RuleB x y') (hu : ∀ x', Before x' x → (x', y') ∉ t.edgesB) :
    y' = y ∨ y'.1 < y.1 ∨ y'.1 = y.1 ∧ y'.2 < y.2 :=
  join_first pairwise_cells (List.pairwise_reverse.mpr pairwise_cells) h
    (List.mem_reverse.mpr hy') hr hu

private theorem card_le_of_edges {r : ℕ × ℕ → ℕ × ℕ → Prop} [DecidableRel r]
    {s s' : Finset (ℕ × ℕ)} (h : ∀ x ∈ s, ∃ y ∈ s', (x, y) ∈ join r t.cells t.cells.reverse) :
    #s ≤ #s' :=
  card_le_card_of_forall_subsingleton _ h fun _ _ _ hx _ hx' ↦
    join_injective (List.nodup_reverse.mpr nodup_cells) hx.2 hx'.2

section Union

variable {p : ℕ × ℕ → Prop} [DecidablePred p]

private theorem countP_restrictRow_succ_le (ht : t.IsTableau) (hp : t.IsUnion p) {P Q : ℕ → Bool}
    (h : ∀ k l, l < max 1 k → P k → Q l) (i : ℕ) :
    (t.restrictRow p (i + 1)).countP P ≤ (t.restrictRow p i).countP Q := by
  rw [countP_restrictRow, countP_restrictRow]
  refine card_le_of_edges (t := t) (r := t.RuleA) fun x hx ↦ ?_
  simp only [mem_filter, List.mem_toFinset] at hx ⊢
  obtain ⟨hx, hi, hpx, hP⟩ := hx
  obtain ⟨y, hy⟩ := ht.exists_edgeA hx (by omega)
  obtain ⟨-, hy', hr⟩ := of_mem_join hy
  exact ⟨y, ⟨List.mem_reverse.mp hy', by have := hr.1; omega,
    (hp _ (List.mem_append_left _ hy)).mp hpx, h _ _ hr.2 hP⟩, hy⟩

private theorem restrictRow_eq_nil (ht : t.IsTableau) (hp : t.IsUnion p) {i : ℕ}
    (h : t.restrictRow p i = []) : t.restrictRow p (i + 1) = [] := by
  have := countP_restrictRow_succ_le ht hp (P := fun _ ↦ true) (Q := fun _ ↦ true) (by simp) i
  simpa [h] using this

private theorem getD_filter_ne_nil {L : List (List ℕ)}
    (h : ∀ i, L.getD i [] = [] → L.getD (i + 1) [] = []) (i : ℕ) :
    (L.filter (· ≠ [])).getD i [] = L.getD i [] := by
  induction L generalizing i with
  | nil => rfl
  | cons r L ih =>
    have ih := ih fun i ↦ by simpa using h (i + 1)
    by_cases hr : r = []
    · subst hr
      have h0 (i : ℕ) : ([] :: L).getD i [] = [] := by
        induction i with
        | zero => rfl
        | succ i hi => exact h i hi
      rw [h0, List.filter_cons_of_neg (by simp), ih]
      exact h0 (i + 1)
    · rw [List.filter_cons_of_pos (by simpa using hr)]
      cases i with
      | zero => rfl
      | succ i => simpa using ih i

private theorem row_map_restrictRow (i : ℕ) :
    ((List.range t.length).map (t.restrictRow p)).getD i [] = t.restrictRow p i := by
  by_cases hi : i < t.length
  · simp [hi]
  · simp [hi, restrictRow, row]

/-- The rows of a union of components are obtained by closing the gaps. -/
theorem IsTableau.row_restrict (ht : t.IsTableau) (hp : t.IsUnion p) (i : ℕ) :
    (t.restrict p).row i = t.restrictRow p i := by
  rw [row, restrict, getD_filter_ne_nil, row_map_restrictRow]
  intro i
  rw [row_map_restrictRow, row_map_restrictRow]
  exact restrictRow_eq_nil ht hp

private theorem restrictRow_sublist (i : ℕ) : (t.restrictRow p i).Sublist (t.row i) := by
  conv_rhs => rw [← restrictRow_of_forall (p := fun _ ↦ True) fun _ _ ↦ trivial]
  exact (by simp : ((List.range (t.row i).length).filter fun j ↦ p (i, j)).Sublist _).map _

/-- Every union of components of the graph on the cells of a tableau is again a tableau. -/
theorem IsTableau.restrict (ht : t.IsTableau) (hp : t.IsUnion p) : (t.restrict p).IsTableau where
  row_ne r hr := by simpa using (List.mem_filter.mp hr).2
  row_weak r hr := by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
    exact (pairwise_row ht i).sublist (restrictRow_sublist i)
  zeros i := by
    rw [ht.row_restrict hp, ht.row_restrict hp]
    exact countP_restrictRow_succ_le ht hp (by simp; omega) i
  column i k := by
    rw [ht.row_restrict hp, ht.row_restrict hp]
    exact countP_restrictRow_succ_le ht hp (by simp; omega) i
  lattice i k := by
    simp only [ht.row_restrict hp, List.count_eq_countP]
    rw [sum_countP_restrictRow, sum_countP_restrictRow]
    refine card_le_of_edges (t := t) (r := t.RuleB) fun x hx ↦ ?_
    simp only [mem_filter, List.mem_toFinset, beq_iff_eq] at hx ⊢
    obtain ⟨hx, hi, hpx, hk⟩ := hx
    obtain ⟨y, hy⟩ := ht.exists_edgeB hx (by omega)
    obtain ⟨-, hy', -, hr, hlt⟩ := of_mem_join hy
    exact ⟨y, ⟨List.mem_reverse.mp hy', by omega,
      (hp _ (List.mem_append_right _ hy)).mp hpx, by omega⟩, hy⟩

end Union

/-! ### Boundaries -/

section Boundary

/-- The diagram with the row lengths `f 0, …, f (n - 1)`, if these decrease weakly. -/
def shape (f : ℕ → ℕ) (n : ℕ) : YoungDiagram where
  cells := (range n ×ˢ range (f 0)).filter fun c ↦ ∀ i ≤ c.1, c.2 < f i
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨hi, hj⟩ h
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at h ⊢
    exact ⟨⟨hi.trans_lt h.1.1, hj.trans_lt h.1.2⟩, fun k hk ↦ hj.trans_lt (h.2 k (hk.trans hi))⟩

private theorem rowLen_shape {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, f (i + 1) ≤ f i) (hn : f n = 0)
    (i : ℕ) : (shape f n).rowLen i = f i := by
  have hf := antitone_nat_of_succ_le hf
  refine eq_of_forall_lt_iff fun j ↦ ?_
  rw [← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_cells]
  simp only [shape, mem_filter, mem_product, mem_range]
  refine ⟨fun h ↦ h.2 i le_rfl, fun h ↦
    ⟨⟨?_, h.trans_le (hf (Nat.zero_le i))⟩, fun k hk ↦ h.trans_le (hf hk)⟩⟩
  by_contra hi
  exact absurd (h.trans_le (hf (not_lt.mp hi))) (by simp [hn])

/-- The boundary of a tableau. The row lengths of the inputs are the numbers of zeros in the rows
and the numbers of the entries `1, 2, …`, and the row lengths of the output are the lengths of the
rows. -/
def boundary (t : Filling) : DiagramTriple where
  left := shape (fun i ↦ (t.row i).count 0) t.length
  right := shape (fun k ↦ t.flatten.count (k + 1)) t.length
  output := shape (fun i ↦ (t.row i).length) t.length

private theorem row_eq_nil {i : ℕ} (h : t.length ≤ i) : t.row i = [] := by
  simp [row, List.getElem?_eq_none h]

private theorem count_flatten {n : ℕ} (hn : t.length ≤ n) (k : ℕ) :
    t.flatten.count k = ∑ r ∈ range n, (t.row r).count k := by
  rw [← sum_subset (range_subset_range.mpr hn) fun r _ hr ↦ by
    rw [row_eq_nil (by simpa using hr), List.count_nil]]
  clear hn
  induction t with
  | nil => simp
  | cons r t ih =>
    rw [List.flatten_cons, List.count_append, ih, List.length_cons, sum_range_succ', add_comm]
    rfl

/-- The entries of row `i`, counted from `0`, are at most `i + 1`. -/
private theorem sum_count_eq_zero (ht : t.IsTableau) {x k : ℕ} (h : x < k) :
    ∑ r ∈ range x, (t.row r).count k = 0 := by
  induction x generalizing k with
  | zero => simp
  | succ x ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
    exact Nat.le_zero.mp ((ht.lattice x k).trans (ih (by omega)).le)

theorem IsTableau.rowLen_left (ht : t.IsTableau) (i : ℕ) :
    t.boundary.left.rowLen i = (t.row i).count 0 :=
  rowLen_shape (f := fun i ↦ (t.row i).count 0) ht.zeros (by simp [row_eq_nil]) i

theorem IsTableau.rowLen_right (ht : t.IsTableau) (k : ℕ) :
    t.boundary.right.rowLen k = t.flatten.count (k + 1) := by
  refine rowLen_shape (f := fun k ↦ t.flatten.count (k + 1)) (fun k ↦ ?_) ?_ k
  · rw [count_flatten (Nat.le_succ _), count_flatten le_rfl]
    exact ht.lattice _ k
  · rw [count_flatten le_rfl]
    exact sum_count_eq_zero ht (Nat.lt_succ_self _)

theorem IsTableau.rowLen_output (ht : t.IsTableau) (i : ℕ) :
    t.boundary.output.rowLen i = (t.row i).length := by
  refine rowLen_shape (f := fun i ↦ (t.row i).length) (fun i ↦ ?_) (by simp [row_eq_nil]) i
  have := countP_restrictRow_succ_le ht (p := fun _ ↦ True) (fun _ _ ↦ .rfl)
    (P := fun _ ↦ true) (Q := fun _ ↦ true) (by simp) i
  simpa [restrictRow_of_forall] using this

private theorem IsTableau.eq_of_count (ht : t.IsTableau) {s : Filling} (hs : s.IsTableau)
    (h : ∀ i k, (s.row i).count k = (t.row i).count k) : s = t := by
  have hrow (i : ℕ) : s.row i = t.row i :=
    (List.perm_iff_count.mpr (h i)).eq_of_pairwise' (pairwise_row hs i) (pairwise_row ht i)
  have hlt {u : Filling} (hu : u.IsTableau) (i : ℕ) : i < u.length ↔ u.row i ≠ [] := by
    refine ⟨fun hi ↦ ?_, fun hi ↦ not_le.mp fun hn ↦ hi (row_eq_nil hn)⟩
    rw [row, List.getD_eq_getElem _ _ hi]
    exact hu.row_ne _ (List.getElem_mem hi)
  refine List.ext_getElem (eq_of_forall_lt_iff fun i ↦ by rw [hlt hs, hlt ht, hrow]) ?_
  intro i hi hi'
  simpa [row, hi, hi'] using hrow i

/-! ### Sums of boundaries -/

section Sums

variable {p p₁ p₂ : ℕ × ℕ → Prop} [DecidablePred p] [DecidablePred p₁] [DecidablePred p₂]

private theorem countP_restrictRow_add (h : ∀ c, p c ↔ p₁ c ∨ p₂ c) (hd : ∀ c, p₁ c → ¬p₂ c)
    (P : ℕ → Bool) (i : ℕ) : (t.restrictRow p i).countP P =
      (t.restrictRow p₁ i).countP P + (t.restrictRow p₂ i).countP P := by
  simp only [countP_restrictRow]
  rw [← card_union_of_disjoint, ← filter_or]
  · exact congrArg card (filter_congr fun c _ ↦ by rw [h]; tauto)
  · exact disjoint_filter.mpr fun c _ h₁ h₂ ↦ hd c h₁.2.1 h₂.2.1

private theorem countP_row_restrict_add (ht : t.IsTableau) (hp₁ : t.IsUnion p₁)
    (hp₂ : t.IsUnion p₂) (h : ∀ c, p c ↔ p₁ c ∨ p₂ c) (hd : ∀ c, p₁ c → ¬p₂ c) (P : ℕ → Bool)
    (i : ℕ) : ((t.restrict p).row i).countP P =
      ((t.restrict p₁).row i).countP P + ((t.restrict p₂).row i).countP P := by
  have hp : t.IsUnion p := fun e he ↦ by rw [h, h, hp₁ e he, hp₂ e he]
  rw [ht.row_restrict hp, ht.row_restrict hp₁, ht.row_restrict hp₂]
  exact countP_restrictRow_add h hd P i

private theorem length_restrict_le : (t.restrict p).length ≤ t.length :=
  (List.length_filter_le _ _).trans (by simp)

private theorem rowLen_boundary_add (ht : t.IsTableau) (hp₁ : t.IsUnion p₁) (hp₂ : t.IsUnion p₂)
    (h : ∀ c, p c ↔ p₁ c ∨ p₂ c) (hd : ∀ c, p₁ c → ¬p₂ c) (r : Role) (i : ℕ) :
    ((t.restrict p).boundary.diagram r).rowLen i =
      ((t.restrict p₁).boundary.diagram r).rowLen i +
        ((t.restrict p₂).boundary.diagram r).rowLen i := by
  have hp : t.IsUnion p := fun e he ↦ by rw [h, h, hp₁ e he, hp₂ e he]
  have key := countP_row_restrict_add ht hp₁ hp₂ h hd
  cases r
  · simp only [DiagramTriple.diagram, (ht.restrict _).rowLen_left, hp, hp₁, hp₂]
    exact key _ i
  · simp only [DiagramTriple.diagram, (ht.restrict _).rowLen_right, hp, hp₁, hp₂,
      count_flatten length_restrict_le, ← sum_add_distrib]
    exact sum_congr rfl fun r _ ↦ key _ r
  · simp only [DiagramTriple.diagram, (ht.restrict _).rowLen_output, hp, hp₁, hp₂]
    simpa using key (fun _ ↦ true) i

private theorem restrict_congr (h : ∀ c ∈ t.cells, p c ↔ p₁ c) : t.restrict p = t.restrict p₁ := by
  have (i : ℕ) : t.restrictRow p i = t.restrictRow p₁ i := by
    rw [restrictRow, restrictRow]
    congr 1
    refine List.filter_congr fun j hj ↦ ?_
    simp [h (i, j) (mem_cells.mpr (List.mem_range.mp hj))]
  rw [restrict, restrict, funext this]

private theorem restrict_of_forall (ht : t.IsTableau) (h : ∀ c ∈ t.cells, p c) :
    t.restrict p = t := by
  rw [restrict_congr (p₁ := fun _ ↦ True) fun c hc ↦ iff_true_intro (h c hc)]
  have hu : t.IsUnion fun _ ↦ True := fun _ _ ↦ .rfl
  refine ht.eq_of_count (ht.restrict hu) fun i k ↦ ?_
  rw [ht.row_restrict hu, restrictRow_of_forall fun _ _ ↦ trivial]

private theorem sum_flatten {F : Filling → ℕ} (h₀ : F [] = 0)
    (hF : ∀ (p p₁ p₂ : ℕ × ℕ → Prop) [DecidablePred p] [DecidablePred p₁] [DecidablePred p₂],
      t.IsUnion p₁ → t.IsUnion p₂ → (∀ c, p c ↔ p₁ c ∨ p₂ c) → (∀ c, p₁ c → ¬p₂ c) →
      F (t.restrict p) = F (t.restrict p₁) + F (t.restrict p₂))
    {L : List (List (ℕ × ℕ))} (hL : ∀ C ∈ L, t.IsUnion (· ∈ C)) (hd : L.flatten.Nodup) :
    F (t.restrict (· ∈ L.flatten)) = (L.map fun C ↦ F (t.restrict (· ∈ C))).sum := by
  induction L with
  | nil =>
    have : t.restrict (· ∈ ([] : List (List (ℕ × ℕ))).flatten) = [] := by
      simp [Filling.restrict, restrictRow]
    rw [this, h₀]
    rfl
  | cons C L ih =>
    have hL' := fun D hD ↦ hL D (List.mem_cons_of_mem _ hD)
    rw [List.flatten_cons, List.nodup_append'] at hd
    rw [List.map_cons, List.sum_cons, ← ih hL' hd.2.1]
    refine hF _ _ _ (hL C List.mem_cons_self) (fun e he ↦ ?_) (fun c ↦ by simp) hd.2.2
    simp only [List.mem_flatten]
    exact exists_congr fun D ↦ and_congr_right fun hD ↦ hL' D hD e he

private theorem nodup_flatten {L : List (List (ℕ × ℕ))} (h : L.Sublist t.components) :
    L.flatten.Nodup :=
  (t.flatten_components_perm.nodup_iff.mpr nodup_cells).sublist h.flatten

/-- The boundary of a union of components is the rowwise sum of the boundaries of the
components. -/
theorem IsTableau.rowLen_boundary_restrict (ht : t.IsTableau) (hp : t.IsUnion p) (r : Role)
    (i : ℕ) : ((t.restrict p).boundary.diagram r).rowLen i =
      ((t.components.filter fun C ↦ ∀ c ∈ C, p c).map fun C ↦
        ((t.restrict (· ∈ C)).boundary.diagram r).rowLen i).sum := by
  rw [restrict_congr (p₁ := (· ∈ (t.components.filter fun C ↦ ∀ c ∈ C, p c).flatten))]
  · refine sum_flatten (F := fun U ↦ (U.boundary.diagram r).rowLen i) ?_
      (fun _ _ _ ↦ fun h₁ h₂ h hd ↦ rowLen_boundary_add ht h₁ h₂ h hd r i)
      (fun C hC ↦ isUnion_of_mem_components (List.mem_filter.mp hC).1)
      (nodup_flatten List.filter_sublist)
    cases r <;> exact rowLen_shape (fun _ ↦ le_rfl) rfl i
  · intro c hc
    simp only [List.mem_flatten, List.mem_filter, decide_eq_true_eq]
    refine ⟨fun h ↦ ?_, fun ⟨C, hC, h⟩ ↦ hC.2 c h⟩
    obtain ⟨C, hC, hcC⟩ := List.mem_flatten.mp (t.flatten_components_perm.mem_iff.mpr hc)
    refine ⟨C, ⟨hC, fun d hd ↦ ?_⟩, hcC⟩
    exact (blocks_connected (R := fun x y ↦ p x ↔ p y) (fun _ _ ↦ .rfl) Iff.symm Iff.trans hp hC
      hcC hd).mp h

private theorem restrict_components (ht : t.IsTableau) :
    t.restrict (· ∈ t.components.flatten) = t :=
  restrict_of_forall ht fun _ hc ↦ t.flatten_components_perm.mem_iff.mpr hc

/-- The boundary of a tableau is the rowwise sum of the boundaries of its pieces. -/
theorem IsTableau.rowLen_boundary (ht : t.IsTableau) (r : Role) (i : ℕ) :
    (t.boundary.diagram r).rowLen i =
      (t.pieces.map fun U ↦ (U.boundary.diagram r).rowLen i).sum := by
  have := sum_flatten (t := t) (F := fun U ↦ (U.boundary.diagram r).rowLen i)
    (by cases r <;> exact rowLen_shape (fun _ ↦ le_rfl) rfl i)
    (fun _ _ _ ↦ fun h₁ h₂ h hd ↦ rowLen_boundary_add ht h₁ h₂ h hd r i)
    (fun C hC ↦ isUnion_of_mem_components hC) (nodup_flatten (.refl _))
  rw [restrict_components ht] at this
  rw [this, pieces, List.map_map]
  rfl

/-- The number of entries `k` in row `i` of a tableau is the sum of these numbers for its
pieces. -/
theorem IsTableau.count_row (ht : t.IsTableau) (i k : ℕ) :
    (t.row i).count k = (t.pieces.map fun U ↦ (U.row i).count k).sum := by
  have := sum_flatten (t := t) (F := fun U ↦ (U.row i).count k) rfl
    (fun _ _ _ ↦ fun h₁ h₂ h hd ↦ countP_row_restrict_add ht h₁ h₂ h hd (· == k) i)
    (fun C hC ↦ isUnion_of_mem_components hC) (nodup_flatten (.refl _))
  rw [restrict_components ht] at this
  rw [this, pieces, List.map_map]
  rfl

/-- The pieces of a tableau are tableaux. -/
theorem IsTableau.of_mem_pieces (ht : t.IsTableau) {U : Filling} (hU : U ∈ t.pieces) :
    U.IsTableau := by
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hU
  exact ht.restrict (isUnion_of_mem_components hC)

end Sums

end Boundary

/-! ### Littlewood–Richardson coefficients -/

section Coefficient

open TauCeti SkewSemistandardYoungTableau

section LRTableau

variable {lam mu nu : YoungDiagram} (T : LRTableau lam nu mu)

/-- The filling of `ν` by the entries of a Littlewood–Richardson tableau of shape `ν / λ`, which
are counted from `1`, and by zeros on `λ`. -/
def ofLRTableau : Filling :=
  (List.range (nu.colLen 0)).map fun i ↦ (List.range (nu.rowLen i)).map fun j ↦
    if j < lam.rowLen i then 0 else T.val i j + 1

private theorem row_ofLRTableau (i : ℕ) : (ofLRTableau T).row i =
    (List.range (nu.rowLen i)).map fun j ↦ if j < lam.rowLen i then 0 else T.val i j + 1 := by
  by_cases hi : i < nu.colLen 0
  · simp [row, ofLRTableau, hi]
  · simp [row, ofLRTableau, hi, YoungDiagram.rowLen_eq_zero_iff.mpr (not_lt.mp hi)]

private theorem countP_map_range (n : ℕ) (f : ℕ → ℕ) (P : ℕ → Bool) :
    ((List.range n).map f).countP P = #{j ∈ range n | P (f j)} := by
  rw [List.countP_map, countP_eq_card List.nodup_range, List.toFinset_range]
  rfl

private theorem count_zero_ofLRTableau (i : ℕ) :
    ((ofLRTableau T).row i).count 0 = lam.rowLen i := by
  have hle := YoungDiagram.rowLen_le_of_le T.val.le i
  rw [row_ofLRTableau, List.count_eq_countP, countP_map_range]
  conv_rhs => rw [← card_range (lam.rowLen i)]
  congr 1
  ext j
  simp only [mem_filter, mem_range, beq_iff_eq]
  split_ifs <;> simp <;> omega

private theorem count_succ_ofLRTableau (i k : ℕ) :
    ((ofLRTableau T).row i).count (k + 1) = T.val.rowCount i k := by
  rw [row_ofLRTableau, List.count_eq_countP, countP_map_range, rowCount_def]
  congr 1
  ext j
  simp only [mem_filter, mem_range, beq_iff_eq, mem_Ico]
  split_ifs <;> simp <;> omega

private theorem countP_lt (l : List ℕ) (k : ℕ) :
    l.countP (· < k + 1) = l.count 0 + ∑ i ∈ range k, l.count (i + 1) := by
  have h (k : ℕ) : l.countP (· < k + 1) = l.countP (· < k) + l.count k := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.countP_cons, List.count_cons, ih, decide_eq_true_eq, beq_iff_eq]
      split_ifs <;> omega
  induction k with
  | zero => simpa using h 0
  | succ k ih => rw [h, ih, sum_range_succ, add_assoc]

/-- The filling of a Littlewood–Richardson tableau is a tableau. -/
theorem isTableau_ofLRTableau : (ofLRTableau T).IsTableau where
  row_ne r hr := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    simpa using (YoungDiagram.rowLen_pos_iff.mpr (List.mem_range.mp hi)).ne'
  row_weak r hr := by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
    refine List.pairwise_map.mpr (List.pairwise_lt_range.imp_of_mem fun {j j'} _ hj' h ↦ ?_)
    have := T.val.row_weak h (YoungDiagram.mem_iff_lt_rowLen.mpr (List.mem_range.mp hj'))
    split_ifs <;> omega
  zeros i := by
    simpa only [count_zero_ofLRTableau] using lam.rowLen_anti _ _ (Nat.le_succ i)
  column i k := by
    have h : ∀ l, decide (l ≤ k + 1) = decide (l < k + 1 + 1) := fun l ↦
      decide_eq_decide.mpr Nat.lt_succ_iff.symm
    simp only [h, countP_lt, count_zero_ofLRTableau, count_succ_ofLRTableau]
    exact T.val.rowLen_add_sum_range_rowCount_succ_le i k
  lattice i k := by
    simpa only [count_succ_ofLRTableau] using
      (isLatticeWord_readingWord_iff T.val).mp T.property.2 k i

/-- The boundary of the filling of a Littlewood–Richardson tableau of shape `ν / λ` and content `μ`
is `(λ, μ, ν)`. -/
theorem boundary_ofLRTableau : (ofLRTableau T).boundary = ⟨lam, mu, nu⟩ := by
  have ht := isTableau_ofLRTableau T
  have h₁ : (ofLRTableau T).boundary.left = lam := YoungDiagram.rowLen_injective <| funext fun i ↦
    (ht.rowLen_left i).trans (count_zero_ofLRTableau T i)
  have h₂ : (ofLRTableau T).boundary.right = mu := by
    refine YoungDiagram.rowLen_injective <| funext fun k ↦ ?_
    rw [ht.rowLen_right, count_flatten (n := nu.colLen 0) (by simp [ofLRTableau]),
      ← T.property.1, ← T.val.sum_range_rowCount_eq_content k le_rfl]
    simp only [count_succ_ofLRTableau]
  have h₃ : (ofLRTableau T).boundary.output = nu := YoungDiagram.rowLen_injective <| funext fun i ↦
    (ht.rowLen_output i).trans (by simp [row_ofLRTableau])
  exact congr (congr (congrArg _ h₁) h₂) h₃

end LRTableau

/-- Every tableau is the filling of a Littlewood–Richardson tableau. -/
theorem IsTableau.exists_ofLRTableau (ht : t.IsTableau) :
    ∃ T : LRTableau t.boundary.left t.boundary.output t.boundary.right, ofLRTableau T = t := by
  have hle : t.boundary.left ≤ t.boundary.output := fun ⟨i, j⟩ h ↦ by
    have h := YoungDiagram.mem_iff_lt_rowLen.mp h
    rw [ht.rowLen_left] at h
    exact YoungDiagram.mem_iff_lt_rowLen.mpr
      (h.trans_le (List.count_le_length.trans (ht.rowLen_output i).ge))
  have hzero (i l : ℕ) (hl : t.length ≤ l) : (t.row i).count (l + 1) = 0 := by
    by_cases hi : i < t.length
    · exact (sum_eq_zero_iff.mp (sum_count_eq_zero ht (Nat.lt_succ_of_le hl))) i (mem_range.mpr hi)
    · simp [row_eq_nil (not_lt.mp hi)]
  have hsum (i : ℕ) : ∑ l ∈ range t.length, (t.row i).count (l + 1) =
      t.boundary.output.rowLen i - t.boundary.left.rowLen i := by
    have : (t.row i).countP (· < t.length + 1) = (t.row i).length := by
      refine List.countP_eq_length.mpr fun k hk ↦ ?_
      by_contra h
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by simp at h; omega)
      exact List.count_eq_zero.mp (hzero i l (by simpa using h)) hk
    rw [ht.rowLen_left, ht.rowLen_output, ← this, countP_lt]
    omega
  let T := ofRowCount hle t.length (fun i l ↦ (t.row i).count (l + 1)) hsum fun i x ↦ by
    rw [ht.rowLen_left, ht.rowLen_left]
    simpa only [← Nat.lt_succ_iff, countP_lt] using ht.column i x
  have hT (i k : ℕ) : T.rowCount i k = (t.row i).count (k + 1) :=
    rowCount_ofRowCount hle hsum _ hzero i k
  have hcol : t.boundary.output.colLen 0 ≤ t.length := by
    rw [← YoungDiagram.rowLen_eq_zero_iff, ht.rowLen_output, row_eq_nil le_rfl]; rfl
  let T' : LRTableau t.boundary.left t.boundary.output t.boundary.right := ⟨T, funext fun k ↦ by
    rw [← T.sum_range_rowCount_eq_content k hcol, ht.rowLen_right, count_flatten le_rfl]
    simp only [hT], (isLatticeWord_readingWord_iff T).mpr fun k x ↦ by
      simpa only [hT] using ht.lattice x k⟩
  refine ⟨T', ht.eq_of_count (isTableau_ofLRTableau T') fun i k ↦ ?_⟩
  cases k with
  | zero => rw [count_zero_ofLRTableau, ht.rowLen_left]
  | succ k => rw [count_succ_ofLRTableau]; exact hT i k

/-- The Littlewood–Richardson coefficient of a triple is the number of tableaux with this
boundary. -/
theorem coefficient_eq_card (D : DiagramTriple) : LR.coefficient D.left D.right D.output =
    Nat.card {t : Filling // t.IsTableau ∧ t.boundary = D} := by
  refine Nat.card_eq_of_bijective (fun T ↦ ⟨ofLRTableau T, isTableau_ofLRTableau T,
    boundary_ofLRTableau T⟩) ⟨fun T T' h ↦ Subtype.ext (eq_of_rowCount_eq fun i k ↦ ?_), ?_⟩
  · rw [← count_succ_ofLRTableau, ← count_succ_ofLRTableau, show ofLRTableau T = ofLRTableau T' from
      congrArg Subtype.val h]
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨T, hT⟩ := ht.exists_ofLRTableau
    exact ⟨T, Subtype.ext hT⟩

/-- A triple is LR-one if and only if it is the boundary of exactly one tableau, which is the
tableau of the triple. -/
theorem coefficient_eq_one_iff (D : DiagramTriple) :
    LR.coefficient D.left D.right D.output = 1 ↔
      ∃! t : Filling, t.IsTableau ∧ t.boundary = D := by
  rw [coefficient_eq_card, Nat.card_eq_one_iff_exists]
  exact ⟨fun ⟨t, h⟩ ↦ ⟨t, t.2, fun s hs ↦ congrArg Subtype.val (h ⟨s, hs⟩)⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨⟨t, ht⟩, fun s ↦ Subtype.ext (h s s.2)⟩⟩

/-- The Littlewood–Richardson coefficient of the boundary of a tableau is positive. -/
theorem IsTableau.coefficient_pos (ht : t.IsTableau) :
    0 < LR.coefficient t.boundary.left t.boundary.right t.boundary.output :=
  have ⟨T, _⟩ := ht.exists_ofLRTableau
  have : Nonempty (LRTableau t.boundary.left t.boundary.output t.boundary.right) := ⟨T⟩
  Nat.card_pos

/-- If the boundary of a tableau is an LR-one triple, then so is the boundary of every union of
components. -/
theorem IsTableau.coefficient_restrict_eq_one (ht : t.IsTableau)
    (hOne : LR.coefficient t.boundary.left t.boundary.right t.boundary.output = 1)
    {p : ℕ × ℕ → Prop} [DecidablePred p] (hp : t.IsUnion p) :
    LR.coefficient (t.restrict p).boundary.left (t.restrict p).boundary.right
      (t.restrict p).boundary.output = 1 := by
  let U (b : Bool) := t.restrict fun c ↦ decide (p c) = b
  have hU (b : Bool) : t.IsUnion fun c ↦ decide (p c) = b := fun e he ↦ by
    simp only [decide_eq_decide.mpr (hp e he)]
  have hsum (r : Role) : LR.rowSum univ (fun b ↦ (U b).boundary.diagram r) =
      t.boundary.diagram r := YoungDiagram.rowLen_injective <| funext fun i ↦ by
    have := rowLen_boundary_add (p := fun _ ↦ True) ht (hU true) (hU false) (by simp; tauto)
      (by simp) r i
    rw [LR.rowLen_rowSum, Fintype.sum_bool, ← this, restrict_of_forall ht fun _ _ ↦ trivial]
  have := LR.local_coefficient_eq_one_of_rowSum univ (fun b ↦ (U b).boundary.left)
    (fun b ↦ (U b).boundary.right) (fun b ↦ (U b).boundary.output)
    (fun b _ ↦ (ht.restrict (hU b)).coefficient_pos) ?_ (mem_univ true)
  · simpa [U] using this
  · exact (congr (congr (congrArg _ (hsum .left)) (hsum .right)) (hsum .output)).trans hOne

/-- If the boundary of a tableau is an LR-one triple, then so is the boundary of every piece. -/
theorem IsTableau.coefficient_eq_one_of_mem_pieces (ht : t.IsTableau)
    (hOne : LR.coefficient t.boundary.left t.boundary.right t.boundary.output = 1)
    {U : Filling} (hU : U ∈ t.pieces) :
    LR.coefficient U.boundary.left U.boundary.right U.boundary.output = 1 := by
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hU
  exact ht.coefficient_restrict_eq_one hOne (isUnion_of_mem_components hC)

end Coefficient

end Tableaux

/-- The pieces of the tableau of the triple `(5,4), (5,4), (8,7,3)`. -/
example : (pieces [[0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 2, 2], [1, 2, 2]]).Perm
    [[[0], [1], [2]], [[0], [0], [1]], [[0, 1], [0], [2]], [[0], [0]], [[0], [0]], [[1], [2]],
      [[1], [2]]] := by
  decide

end Filling

end QtSelection.ContentRule
