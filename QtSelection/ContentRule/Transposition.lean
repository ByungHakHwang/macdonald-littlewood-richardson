import QtSelection.ContentRule.Rule

/-!
# The content rule and transposition

If the matrices of a triple and of its transpose satisfy the relation given by
the Lagrangian property, then the transposes of the selected cells are the
cells that are not selected for the transposed triple. The only exception is
that no diagonal cell is selected if all three diagrams are self-conjugate.
-/

namespace QtSelection.ContentRule

open Matrix

section Reindex

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (e : ι ≃ κ) (r : κ → Role) (c : κ → ℤ)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem isNext_equiv (s u : ι) : IsNext (r ∘ e) (c ∘ e) s u ↔ IsNext r c (e s) (e u) := by
  simp [IsNext, e.surjective.forall]

omit [Fintype ι] [Fintype κ] in
theorem raise_equiv : raise (r ∘ e) (c ∘ e) = (raise r c).submatrix e e := by
  ext s t
  simp [raise]

theorem lower_equiv : lower (r ∘ e) (c ∘ e) = (lower r c).submatrix e e := by
  ext s t
  simp [lower, isNext_equiv]

omit [DecidableEq ι] [DecidableEq κ] in
theorem card_filter_equiv (p : κ → Prop) [DecidablePred p] :
    (Finset.univ.filter fun s ↦ p (e s)).card = (Finset.univ.filter p).card := by
  rw [← Finset.card_map e.toEmbedding]
  refine congrArg Finset.card (Finset.ext fun s ↦ ?_)
  simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply]

omit [DecidableEq ι] [DecidableEq κ] in
theorem contents_equiv : contents (c ∘ e) = contents c := by
  unfold contents
  congr 1
  ext k
  simp [e.surjective.exists]

theorem entries_equiv (P : Matrix κ κ ℤ) :
    entries (r ∘ e) (c ∘ e) (P.submatrix e e) = entries r c P := by
  rw [entries, entries, contents_equiv]
  refine List.map_congr_left fun k _ ↦ Entry.ext rfl (card_filter_equiv e fun s ↦ c s = k) ?_
  dsimp only
  rw [raise_equiv, lower_equiv, submatrix_mul_equiv, submatrix_mul_equiv]
  simp only [blockTrace, Finset.sum_filter, submatrix_apply, Function.comp_apply]
  exact e.sum_comp fun s ↦ if c s = k then (lower r c * P * raise r c) s s else 0

theorem occupied_equiv (d : List ℤ) (P : Matrix κ κ ℤ) (s : ι) :
    Occupied (r ∘ e) (c ∘ e) d (P.submatrix e e) s ↔ Occupied r c d P (e s) := by
  have hb : before (r ∘ e) (c ∘ e) s = before r c (e s) :=
    card_filter_equiv e fun t ↦ c t = c (e s) ∧ (r t).tag < (r (e s)).tag
  have ha : after (r ∘ e) (c ∘ e) s = after r c (e s) :=
    card_filter_equiv e fun t ↦ c t = c (e s) ∧ (r (e s)).tag < (r t).tag
  simp only [Occupied, entries_equiv, hb, ha, Function.comp_apply]

end Reindex

variable {T : DiagramTriple}

@[simp] theorem diagram_transpose (T : DiagramTriple) (r : Role) :
    T.transpose.diagram r = (T.diagram r).transpose := by cases r <;> rfl

/-- The transpose of a cell in the same position. -/
def transposeCell (s : Cell) : Cell := (s.1, s.2.swap)

@[simp] theorem transposeCell_transposeCell (s : Cell) : transposeCell (transposeCell s) = s := rfl

theorem transposeCell_mem {a l : ℕ} {s : Cell} :
    transposeCell s ∈ hookCells T.transpose l a ↔ s ∈ hookCells T a l := by
  obtain ⟨r, i, j⟩ := s
  simp only [mem_hookCells, transposeCell, diagram_transpose, hook, arm_transpose, leg_transpose,
    Prod.mk.injEq, YoungDiagram.mem_transpose, Prod.swap_swap]
  rw [and_comm (a := leg _ _ = l)]

theorem transpose_transpose (T : DiagramTriple) : T.transpose.transpose = T := by
  cases T; simp [DiagramTriple.transpose]

/-- Transposition of the cells of a hook. -/
def transposeEquiv (T : DiagramTriple) (a l : ℕ) : hookCells T a l ≃ hookCells T.transpose l a where
  toFun s := ⟨transposeCell s, transposeCell_mem.mpr s.2⟩
  invFun s := ⟨transposeCell s, transposeCell_mem.mp s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The map `J` for the hook `(a,l)`, with the cells of the transposed triple
identified with the cells of the given one. -/
def hookShift (T : DiagramTriple) (a l : ℕ) : Matrix (hookCells T a l) (hookCells T a l) ℤ :=
  shift (fun s ↦ s.1.1) fun s ↦ content s.1

/-- The matrix of the transposed triple is the transform of the complementary
projection. -/
def TransposeRelation (T : DiagramTriple) (P P' : Cell → Cell → ℤ) (a l : ℕ) : Prop :=
  (hookMatrix T.transpose P' l a).submatrix (transposeEquiv T a l) (transposeEquiv T a l) *
      hookShift T a l = hookShift T a l * (1 - hookMatrix T P a l)

theorem diagonalTerms_transpose (T : DiagramTriple) :
    diagonalTerms T.transpose = (diagonalTerms T).map Neg.neg := by
  have hN : T.transpose.left.card + T.transpose.right.card + T.transpose.output.card =
      T.left.card + T.right.card + T.output.card := by simp [DiagramTriple.transpose]
  rw [diagonalTerms, diagonalTerms, hN, List.map_flatMap]
  refine List.flatMap_congr fun i _ ↦ ?_
  rw [List.map_flatMap]
  refine List.flatMap_congr fun r _ ↦ ?_
  have h₁ := arm_transpose (T.diagram r) (i, i)
  have h₂ := leg_transpose (T.diagram r) (i, i)
  rw [Prod.swap_prod_mk] at h₁ h₂
  rw [diagram_transpose, h₁, h₂]
  by_cases h : (i, i) ∈ T.diagram r <;> simp [YoungDiagram.mem_transpose, h]

theorem card_diagram_le (T : DiagramTriple) (r : Role) :
    (T.diagram r).card ≤ T.left.card + T.right.card + T.output.card := by
  cases r <;> simp only [DiagramTriple.diagram] <;> omega

theorem mem_diagonalTerms {T : DiagramTriple} {r : Role} {i : ℕ} (h : (i, i) ∈ T.diagram r) :
    (arm (T.diagram r) (i, i) : ℤ) - leg (T.diagram r) (i, i) ∈ diagonalTerms T := by
  have hi : i < T.left.card + T.right.card + T.output.card :=
    ((YoungDiagram.mem_iff_lt_rowLen.mp h).trans_le (rowLen_le_card _ i)).trans_le
      (card_diagram_le T r)
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_flatMap.mpr ⟨r, ?_, ?_⟩⟩
  · cases r <;> simp
  · simp [h]

/-- A partition is determined by the arms and legs of its diagonal cells. In
particular it is self-conjugate if the arm of every diagonal cell equals its leg. -/
theorem transpose_eq_of_diagonal {D : YoungDiagram}
    (h : ∀ i, (i, i) ∈ D → arm D (i, i) = leg D (i, i)) : D.transpose = D := by
  have hlen : ∀ i, (i, i) ∈ D → D.rowLen i = D.colLen i := fun i hi ↦ by
    have := arm_add_column hi
    have := leg_add_row hi
    have := h i hi
    omega
  have key : ∀ i j, (i, j) ∈ D → (j, i) ∈ D := by
    intro i j hij
    rcases le_total i j with hle | hle
    · have hi : (i, i) ∈ D := D.up_left_mem le_rfl hle hij
      rw [YoungDiagram.mem_iff_lt_colLen, ← hlen i hi]
      exact YoungDiagram.mem_iff_lt_rowLen.mp hij
    · have hj : (j, j) ∈ D := D.up_left_mem hle le_rfl hij
      rw [YoungDiagram.mem_iff_lt_rowLen, hlen j hj]
      exact YoungDiagram.mem_iff_lt_colLen.mp hij
  refine YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ ↦ ?_)
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose]
  exact ⟨key j i, key i j⟩

theorem mem_occupiedCells_transpose {P P' : Cell → Cell → ℤ} {a l : ℕ}
    (h : TransposeRelation T P P' a l) {s : Cell} (hs : s ∈ hookCells T a l)
    (hne : ∃ x ∈ content s :: ((a : ℤ) - l) :: diagonalTerms T, x ≠ 0) :
    transposeCell s ∈ occupiedCells T.transpose P' l a ↔ s ∉ occupiedCells T P a l := by
  rw [mem_occupiedCells hs, mem_occupiedCells (transposeCell_mem.mpr hs)]
  have key := occupied_transpose (r := fun s : hookCells T a l ↦ s.1.1) (c := fun s ↦ content s.1)
    hookCells_injective h (s := ⟨s, hs⟩) hne
  rw [← key]
  have := occupied_equiv (transposeEquiv T a l) (fun s ↦ s.1.1) (fun s ↦ content s.1)
    ((((l : ℤ) - a) :: diagonalTerms T.transpose)) (hookMatrix T.transpose P' l a) ⟨s, hs⟩
  refine this.symm.trans ?_
  have hc : ((fun s : hookCells T.transpose l a ↦ content s.1) ∘ transposeEquiv T a l) =
      fun s ↦ -content s.1 := by
    funext s
    simp [content, transposeEquiv, transposeCell]
  rw [hc, diagonalTerms_transpose]
  simp only [List.map_cons, neg_sub]
  rfl

theorem exists_ne_zero_of_not_diagonal {a l : ℕ} {s : Cell}
    (hex : ¬ (T.transpose = T ∧ content s = 0)) :
    ∃ x ∈ content s :: ((a : ℤ) - l) :: diagonalTerms T, x ≠ 0 := by
  by_contra! hall
  refine hex ⟨?_, hall _ (by simp)⟩
  have h (r : Role) : (T.diagram r).transpose = T.diagram r := transpose_eq_of_diagonal fun i hi ↦ by
    have := hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_diagonalTerms hi)))
    omega
  have h₁ : T.left.transpose = T.left := h .left
  have h₂ : T.right.transpose = T.right := h .right
  have h₃ : T.output.transpose = T.output := h .output
  rw [DiagramTriple.transpose, h₁, h₂, h₃]

/-- A cell is selected if and only if its transpose is not selected for the
transposed triple, except for the diagonal cells of a triple of self-conjugate
diagrams. -/
theorem mem_contentSelection_transpose {P P' : ℕ → ℕ → Cell → Cell → ℤ} {a l : ℕ}
    (h : TransposeRelation T (P a l) (P' l a) a l) {s : Cell} (hs : s ∈ hookCells T a l)
    (hex : ¬ (T.transpose = T ∧ content s = 0)) :
    s ∈ contentSelection T P ↔ transposeCell s ∉ contentSelection T.transpose P' := by
  rw [mem_contentSelection hs, mem_contentSelection (transposeCell_mem.mpr hs),
    mem_occupiedCells_transpose h hs (exists_ne_zero_of_not_diagonal hex)]
  change _ ↔ ¬ (_ ↔ s.1 = .output)
  tauto

/-! ### Self-conjugate diagrams -/

/-- The number of diagonal cells of hook `(a,a)` in one of the diagrams. -/
def diagonalCount (T : DiagramTriple) (r : Role) (a : ℕ) : ℕ :=
  ((hookCells T a a).filter fun s ↦ content s = 0 ∧ s.1 = r).card

/-- The cells of a partition lie on the hooks of its diagonal cells. -/
theorem card_eq_sum_diagonal (D : YoungDiagram) {N : ℕ} (hN : D.card ≤ N) :
    D.card = ∑ i ∈ (Finset.range N).filter fun i ↦ (i, i) ∈ D,
      (arm D (i, i) + leg D (i, i) + 1) := by
  have hmaps : ∀ x ∈ D.cells, min x.1 x.2 ∈ (Finset.range N).filter fun i ↦ (i, i) ∈ D := by
    rintro ⟨i, j⟩ hx
    have hm : (min i j, min i j) ∈ D := D.up_left_mem (min_le_left _ _) (min_le_right _ _) hx
    have := (YoungDiagram.mem_iff_lt_rowLen.mp hm).trans_le ((rowLen_le_card D _).trans hN)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr this, hm⟩
  rw [YoungDiagram.card, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi : (i, i) ∈ D := (Finset.mem_filter.mp hi).2
  have h₁ := arm_add_column hi
  have h₂ := leg_add_row hi
  have hset : (D.cells.filter fun x ↦ min x.1 x.2 = i) =
      ((Finset.Ico i (D.rowLen i)).map ⟨Prod.mk i, Prod.mk_right_injective i⟩) ∪
        (Finset.Ico (i + 1) (D.colLen i)).map ⟨fun k ↦ (k, i), Prod.mk_left_injective i⟩ := by
    ext ⟨k, j⟩
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_union, Finset.mem_map,
      Finset.mem_Ico, Function.Embedding.coeFn_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hm⟩
      rcases le_or_gt k j with hkj | hkj
      · obtain rfl : k = i := by omega
        exact .inl ⟨j, ⟨hkj, YoungDiagram.mem_iff_lt_rowLen.mp hx⟩, rfl, rfl⟩
      · obtain rfl : j = i := by omega
        exact .inr ⟨k, ⟨hkj, YoungDiagram.mem_iff_lt_colLen.mp hx⟩, rfl, rfl⟩
    · rintro (⟨j, h, rfl, rfl⟩ | ⟨k, h, rfl, rfl⟩)
      · exact ⟨YoungDiagram.mem_iff_lt_rowLen.mpr h.2, by omega⟩
      · exact ⟨YoungDiagram.mem_iff_lt_colLen.mpr h.2, by omega⟩
  rw [hset, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map, Nat.card_Ico, Nat.card_Ico]
  · omega
  · refine Finset.disjoint_left.mpr fun x hx hx' ↦ ?_
    simp only [Finset.mem_map, Finset.mem_Ico, Function.Embedding.coeFn_mk] at hx hx'
    obtain ⟨j, -, rfl⟩ := hx
    obtain ⟨k, hk, h⟩ := hx'
    have := congrArg Prod.fst h
    dsimp only at this
    omega

theorem arm_eq_leg_of_transpose_eq {D : YoungDiagram} (h : D.transpose = D) (i : ℕ) :
    arm D (i, i) = leg D (i, i) := by
  have := leg_transpose D (i, i)
  rw [h, Prod.swap_prod_mk] at this
  exact this.symm

theorem diagonalCount_eq (hT : T.transpose = T) (r : Role) (a N : ℕ) (hN : (T.diagram r).card ≤ N) :
    diagonalCount T r a = (((Finset.range N).filter fun i ↦ (i, i) ∈ T.diagram r).filter
      fun i ↦ arm (T.diagram r) (i, i) = a).card := by
  have hD : (T.diagram r).transpose = T.diagram r := by rw [← diagram_transpose, hT]
  refine Eq.trans (congrArg Finset.card (Finset.ext fun ⟨r', i, j⟩ ↦ ?_))
    (Finset.card_map ⟨fun i ↦ (r, (i, i)), fun i j h ↦ by simpa using h⟩)
  simp only [Finset.mem_filter, mem_hookCells, Finset.mem_map, Finset.mem_range,
    Prod.mk.injEq, hook]
  simp only [content]
  constructor
  · rintro ⟨⟨h, h₁, -⟩, h₀, rfl⟩
    obtain rfl : j = i := by omega
    exact ⟨j, ⟨⟨(YoungDiagram.mem_iff_lt_rowLen.mp h).trans_le ((rowLen_le_card _ j).trans hN), h⟩, h₁⟩,
      rfl⟩
  · rintro ⟨k, ⟨⟨-, h⟩, h₁⟩, hk⟩
    have hk : (r, (k, k)) = (r', (i, j)) := hk
    obtain ⟨rfl, rfl, rfl⟩ : r = r' ∧ k = i ∧ k = j := by simpa using hk
    exact ⟨⟨h, h₁, (arm_eq_leg_of_transpose_eq hD k).symm.trans h₁⟩, by omega, rfl⟩

theorem card_diagram_eq_sum (hT : T.transpose = T) (r : Role) {N : ℕ} (hN : (T.diagram r).card ≤ N) :
    (T.diagram r).card = ∑ a ∈ Finset.range N, (2 * a + 1) * diagonalCount T r a := by
  have hD : (T.diagram r).transpose = T.diagram r := by rw [← diagram_transpose, hT]
  rw [card_eq_sum_diagonal _ hN, ← Finset.sum_fiberwise_of_maps_to
    (t := Finset.range N) (g := fun i ↦ arm (T.diagram r) (i, i))]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [diagonalCount_eq hT r a N hN, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := arm_eq_leg_of_transpose_eq hD i
    have := (Finset.mem_filter.mp hi).2
    omega
  · intro i hi
    have hi := (Finset.mem_filter.mp hi).2
    have := arm_add_column hi
    have := rowLen_le_card (T.diagram r) i
    exact Finset.mem_range.mpr (by omega)

theorem diagonalCount_le_one (T : DiagramTriple) (r : Role) (a : ℕ) : diagonalCount T r a ≤ 1 := by
  refine Finset.card_le_one.mpr fun s hs t ht ↦ ?_
  simp only [Finset.mem_filter] at hs ht
  exact congrArg Subtype.val (hookCells_injective ⟨s, hs.1⟩ ⟨t, ht.1⟩ (hs.2.2.trans ht.2.2.symm)
    (hs.2.1.trans ht.2.1.symm))

theorem sum_diagonalCount (T : DiagramTriple) (a : ℕ) :
    ((hookCells T a a).filter fun s ↦ content s = 0).card =
      diagonalCount T .left a + diagonalCount T .right a + diagonalCount T .output a := by
  rw [card_eq_sum_roles]
  simp only [diagonalCount, Finset.filter_filter]

/-- For self-conjugate diagrams, half of the diagonal cells of a hook are
occupied. -/
theorem two_mul_value_diagonal (hT : T.transpose = T) {P : Cell → Cell → ℤ} {a : ℕ}
    (h : TransposeRelation T P P a a) {e : Entry}
    (he : e ∈ finalValues (entries (fun s : hookCells T a a ↦ s.1.1) (fun s ↦ content s.1)
      (hookMatrix T P a a))) (h0 : e.content = 0) : 2 * e.value = e.bound := by
  refine two_mul_value_of_self_transpose hookCells_injective h he h0 (f := e) ?_ h0 rfl
  have h₁ := entries_equiv (transposeEquiv T a a) (fun s ↦ s.1.1) (fun s ↦ content s.1)
    (hookMatrix T.transpose P a a)
  have hc : ((fun s : hookCells T.transpose a a ↦ content s.1) ∘ transposeEquiv T a a) =
      fun s ↦ -content s.1 := by
    funext s
    simp [content, transposeEquiv, transposeCell]
  have h₂ : entries (fun s : hookCells T.transpose a a ↦ s.1.1) (fun s ↦ content s.1)
      (hookMatrix T.transpose P a a) = entries (fun s : hookCells T a a ↦ s.1.1)
        (fun s ↦ content s.1) (hookMatrix T P a a) :=
    congrArg (fun U ↦ entries (fun s : hookCells U a a ↦ s.1.1) (fun s ↦ content s.1)
      (hookMatrix U P a a)) hT
  rw [hc, h₂] at h₁
  rw [← h₁] at he
  exact he

/-- For self-conjugate diagrams with the sizes of a structure constant, if the three diagrams
together have an even number of diagonal cells of each hook, then the output has as many diagonal
cells of each hook as the two inputs together. -/
theorem diagonalCount_output (hT : T.transpose = T) (hsize : T.output.card = T.left.card + T.right.card)
    (heven : ∀ a, 2 ∣ diagonalCount T .left a + diagonalCount T .right a + diagonalCount T .output a)
    (a : ℕ) : diagonalCount T .output a = diagonalCount T .left a + diagonalCount T .right a := by
  let N := T.output.card + a + 1
  have h (r : Role) (hr : (T.diagram r).card ≤ N) := card_diagram_eq_sum hT r hr
  have hl := h .left (by simp only [DiagramTriple.diagram]; omega)
  have hr := h .right (by simp only [DiagramTriple.diagram]; omega)
  have ho := h .output (by simp only [DiagramTriple.diagram]; omega)
  have hle : ∀ b, diagonalCount T .output b ≤ diagonalCount T .left b + diagonalCount T .right b := by
    intro b
    have := heven b
    have := diagonalCount_le_one T .output b
    omega
  have hsum : ∑ b ∈ Finset.range N, (2 * b + 1) * diagonalCount T .output b =
      ∑ b ∈ Finset.range N, (2 * b + 1) * (diagonalCount T .left b + diagonalCount T .right b) := by
    simp only [mul_add, Finset.sum_add_distrib]
    exact ho.symm.trans (hsize.trans (congrArg₂ (· + ·) hl hr))
  have := (Finset.sum_eq_sum_iff_of_le fun b _ ↦ Nat.mul_le_mul_left (2 * b + 1) (hle b)).mp hsum a
    (Finset.mem_range.mpr (by omega))
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

theorem card_filter_hookCells (T : DiagramTriple) (a l : ℕ) (p : Cell → Prop) [DecidablePred p] :
    (Finset.univ.filter fun s : hookCells T a l ↦ p s.1).card = ((hookCells T a l).filter p).card := by
  rw [← Finset.card_map (.subtype _)]
  refine congrArg Finset.card (Finset.ext fun s ↦ ?_)
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ⟨t.2, ht⟩, fun h ↦ ⟨⟨s, h.1⟩, h.2, rfl⟩⟩

/-- If the three diagrams are self-conjugate with the sizes of a structure constant, and the
matrices `P a a` satisfy the transpose relation, then no diagonal cell is selected. -/
theorem not_mem_contentSelection_diagonal (hT : T.transpose = T)
    (hsize : T.output.card = T.left.card + T.right.card) {P : ℕ → ℕ → Cell → Cell → ℤ}
    (h : ∀ a, TransposeRelation T (P a a) (P a a) a a) {s : Cell} (hs : s.2 ∈ T.diagram s.1)
    (h0 : content s = 0) : s ∉ contentSelection T P := by
  have hD (r : Role) : (T.diagram r).transpose = T.diagram r := by rw [← diagram_transpose, hT]
  have hhalf : ∀ a, ∀ t ∈ hookCells T a a, content t = 0 →
      ∃ e ∈ finalValues (entries (fun s : hookCells T a a ↦ s.1.1) (fun s ↦ content s.1)
        (hookMatrix T (P a a) a a)), e.content = 0 ∧ 2 * e.value = e.bound ∧
        e.bound = diagonalCount T .left a + diagonalCount T .right a + diagonalCount T .output a := by
    intro a t ht ht0
    obtain ⟨e, he, hes⟩ := exists_entry (r := fun s : hookCells T a a ↦ s.1.1)
      (c := fun s ↦ content s.1) (hookMatrix T (P a a) a a) ⟨t, ht⟩
    have he0 : e.content = 0 := hes.trans ht0
    refine ⟨e, he, he0, two_mul_value_diagonal hT (h a) he he0, ?_⟩
    rw [bound_eq_card he, he0, ← sum_diagonalCount]
    exact card_filter_hookCells T a a fun s ↦ content s = 0
  have heven : ∀ a, 2 ∣ diagonalCount T .left a + diagonalCount T .right a + diagonalCount T .output a := by
    intro a
    rcases Finset.eq_empty_or_nonempty ((hookCells T a a).filter fun s ↦ content s = 0) with he | ⟨t, ht⟩
    · rw [← sum_diagonalCount, he, Finset.card_empty]
      exact dvd_zero 2
    · obtain ⟨ht, ht0⟩ := Finset.mem_filter.mp ht
      obtain ⟨e, -, -, h₁, h₂⟩ := hhalf a t ht ht0
      omega
  obtain ⟨r, i, j⟩ := s
  obtain rfl : i = j := by simp only [content] at h0; omega
  set a := arm (T.diagram r) (i, i) with ha
  have hmem : (r, (i, i)) ∈ hookCells T a a :=
    mem_hookCells.mpr ⟨hs, Prod.ext rfl (arm_eq_leg_of_transpose_eq (hD r) i).symm⟩
  obtain ⟨e, he, he0, h₁, h₂⟩ := hhalf a _ hmem h0
  have hout := diagonalCount_output hT hsize heven a
  have hone : 0 < diagonalCount T r a :=
    Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hmem, h0, rfl⟩⟩
  have hole := diagonalCount_le_one T .output a
  have hcount : diagonalCount T .output a = 1 := by
    cases r <;> omega
  have hpos : ¬ FirstPositive (e.content :: ((a : ℤ) - a) :: diagonalTerms T) := by
    refine not_firstPositive_of_zero fun x hx ↦ ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact he0
    rcases List.mem_cons.mp hx with rfl | hx
    · exact sub_self _
    · simp only [diagonalTerms, List.mem_flatMap] at hx
      obtain ⟨k, -, r', -, hx⟩ := hx
      split_ifs at hx with hk
      · have := arm_eq_leg_of_transpose_eq (hD r') k
        have := List.mem_singleton.mp hx
        omega
      · simp at hx
  have hocc : (r, (i, i)) ∈ occupiedCells T (P a a) a a ↔
      before (fun s : hookCells T a a ↦ s.1.1) (fun s ↦ content s.1) ⟨_, hmem⟩ = 0 := by
    rw [mem_occupiedCells hmem, occupied_iff he (he0.trans h0.symm)]
    simp only [hpos, and_false, or_false]
    split_ifs <;> omega
  rw [mem_contentSelection hmem, hocc, before, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  have hex (r' : Role) (hr' : 0 < diagonalCount T r' a) :
      ∃ t : hookCells T a a, content t.1 = 0 ∧ t.1.1 = r' := by
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hr'
    obtain ⟨ht, h⟩ := Finset.mem_filter.mp ht
    exact ⟨⟨t, ht⟩, h⟩
  have hcnt (t : hookCells T a a) (ht : content t.1 = 0) : 0 < diagonalCount T t.1.1 a :=
    Finset.card_pos.mpr ⟨t.1, Finset.mem_filter.mpr ⟨t.2, ht, rfl⟩⟩
  intro hsel
  by_cases hr : r = .output
  · subst hr
    have hempty := hsel.mpr rfl
    have : 0 < diagonalCount T .left a ∨ 0 < diagonalCount T .right a := by omega
    rcases this with h' | h' <;> obtain ⟨t, ht, htr⟩ := hex _ h' <;>
      exact hempty (Finset.mem_univ t) ⟨ht.trans h0.symm, by rw [htr]; simp [Role.tag]⟩
  · refine hr (hsel.mp fun t _ ht ↦ ?_)
    have h₃ := hcnt t (ht.1.trans h0)
    have h₄ := ht.2
    generalize t.1.1 = r' at h₃ h₄
    cases r <;> cases r' <;> simp [Role.tag] at h₄ hr
    omega

end QtSelection.ContentRule
