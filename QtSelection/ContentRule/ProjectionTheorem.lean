import QtSelection.ContentRule.RankBound

/-!
# The projections of a tableau and the content rule

For every triple with Littlewood–Richardson coefficient one, the recursion computes the right
projections onto the spaces of readings from the tableau of the triple. So these projections exist,
and their matrices have integer entries. The result does not depend on the order in which the
operators of the pieces are inserted, and the power one suffices for the reverse of a compatible
order.

A triple of diagrams with coefficient one has only one tableau, so the content rule selects cells
of the three diagrams that depend only on the triple. The structure coefficient of the Macdonald
polynomials is the product given by the selected cells, and transposition exchanges the selected
cells with the other cells, except for the diagonal cells of three self-conjugate diagrams. If the
two inputs are exchanged, then the projections correspond, and the signed number of the selected
cells of every hook and content does not change.
-/

noncomputable section

namespace QtSelection.ContentRule

open Finset Matrix Geometry Geometry.Replication

/-! ### The pieces of a tableau -/

/-- For the tableau of a triple with coefficient one, the form `E` of the row lengths has the value
one for each piece, and the pieces can be ordered such that it vanishes for a piece and every later
piece that is different from it. -/
theorem descentOrder : DescentOrder := fun _ ht hOne _ hN ↦
  ⟨fun _ hU ↦ rowForm_piece_self ht hOne hN hU, exists_perm_pieces ht hOne hN⟩

/-- If the tableau of a triple with coefficient one and more than one cell in the output has only one
piece, then the tableau of the transposed triple with exchanged inputs has at least two pieces. -/
theorem descentStep : DescentStep := fun _ _ ht ht' hOne h hCard hPiece ↦
  two_le_length_pieces_transpose ht ht' hOne h hCard hPiece

/-- The rule that inserts the operators in the reverse of an order of the pieces as above, with the
power one, is valid. -/
theorem fastRule_isValid : fastRule.IsValid := isValid_fastRule descentOrder

/-! ### The projections of a tableau -/

namespace Filling.IsTableau

variable {t : Filling} {s s' : InsertionRule} (ht : t.IsTableau)
  (hOne : LR.coefficient t.boundary.left t.boundary.right t.boundary.output = 1)
include ht hOne

/-- The recursion computes the right projections onto the spaces of readings of the boundary of a
tableau. In particular they exist, and their matrices have integer entries. -/
theorem isProjectionFamily (hs : s.IsValid) :
    IsProjectionFamily t.boundary (tableEntries (projectionTables s t)) :=
  isProjectionFamily_projectionTables descentOrder descentStep contentRank @rowSpace_rowSum ht hOne
    hs

/-- The matrices of the projections do not depend on the choices in the recursion. -/
theorem hookMatrix_eq (hs : s.IsValid) (hs' : s'.IsValid) (a l : ℕ) :
    hookMatrix t.boundary (tableEntries (projectionTables s t) a l) a l =
      hookMatrix t.boundary (tableEntries (projectionTables s' t) a l) a l :=
  (ht.isProjectionFamily hOne hs).hookMatrix_eq (ht.isProjectionFamily hOne hs') a l

/-- The formula `P = ρ R_a ι` holds for every order in which the operators of the pieces are
inserted, if the power is at least the number of the rows. -/
theorem isReadingTable_insertion (hs : s.IsValid) {S : List (Filling × ℕ)}
    (hS : S.Perm (operatorIndices t)) {m : ℕ} (hm : rowNumber t.boundary ≤ m)
    (a l : ℕ) :
    IsReadingTable t.boundary a l (insertionResult s t a l m S) :=
  isReadingTable_insertionResult descentOrder descentStep contentRank @rowSpace_rowSum ht hOne hs hS
    hm a l

/-- An order of the operators is compatible if the form `E` of the row lengths vanishes for two
different pieces such that an operator of the first one comes before an operator of the second. -/
theorem isCompatible (hs : s.IsValid) {S : List (Filling × ℕ)} (hS : S.Perm (operatorIndices t))
    (h : S.Pairwise fun x y ↦ MayPrecede t.length x.1 y.1) (l : ℕ) :
    IsCompatible (S.map fun x ↦ (operatorTable s t l x).toEnd t.length) :=
  isCompatible_operatorTable descentOrder descentStep contentRank @rowSpace_rowSum ht hOne hs hS h l

/-- If the operators are inserted in the reverse of a compatible order, then the formula
`P = ρ R_a ι` holds for every positive power, in particular for the power one. -/
theorem isReadingTable_insertion_reverse (hs : s.IsValid) {S : List (Filling × ℕ)}
    (hS : S.Perm (operatorIndices t)) {l : ℕ}
    (hc : IsCompatible (S.map fun x ↦ (operatorTable s t l x).toEnd t.length)) {m : ℕ}
    (hm : m ≠ 0) (a : ℕ) : IsReadingTable t.boundary a l (insertionResult s t a l m S.reverse) :=
  isReadingTable_insertionResult_reverse descentOrder descentStep contentRank @rowSpace_rowSum ht
    hOne hs hS hc hm a

omit hOne in
/-- If the output has one cell, then the projection takes a vector to the vector whose values are
the value at the input cell. -/
theorem tableEntries_of_card_eq_one (hCard : t.boundary.output.card = 1) {a l : ℕ} {p q : Cell}
    (hp : p ∈ hookCells t.boundary a l) (hq : q ∈ hookCells t.boundary a l) :
    tableEntries (projectionTables s t) a l p q = if q.1 = .output then 0 else 1 := by
  have hle (r : Role) : t.boundary.diagram r ≤ t.boundary.output := by
    have h (D E : YoungDiagram) (h : LR.coefficient D E t.boundary.output ≠ 0) :
        D ≤ t.boundary.output := not_not.mp fun hD ↦ h (LR.coefficient_eq_zero_of_not_le hD)
    cases r
    · exact h _ _ ht.coefficient_pos.ne'
    · exact h _ _ ((LR.coefficient_comm _ _ _).trans_ne ht.coefficient_pos.ne')
    · exact le_rfl
  have hcells : t.cells.length ≤ 1 := by
    rw [← List.toFinset_card_of_nodup nodup_cells, ← hCard]
    refine card_le_card fun c hc ↦ ?_
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, ht.rowLen_output]
    exact mem_cells.mp (List.mem_toFinset.mp hc)
  have hzero {c : Cell} (hc : c ∈ hookCells t.boundary a l) : c.2 = (0, 0) := by
    have h := hle c.1 (mem_hookCells.mp hc).1
    exact card_le_one.mp hCard.le _ h _ (t.boundary.output.isLowerSet
      (show ((0, 0) : ℕ × ℕ) ≤ c.2 from ⟨Nat.zero_le _, Nat.zero_le _⟩) h)
  obtain ⟨r, i, j⟩ := p
  obtain ⟨r', i', j'⟩ := q
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hzero hp)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hzero hq)
  obtain ⟨hc, hh⟩ := mem_hookCells.mp hp
  have h₁ : arm _ (0, 0) + (0 + 1) = (t.boundary.diagram r).rowLen 0 := arm_add_column hc
  have h₂ : leg _ (0, 0) + (0 + 1) = (t.boundary.diagram r).colLen 0 := leg_add_row hc
  have h₃ := YoungDiagram.rowLen_le_of_le (hle r) 0
  have h₄ := YoungDiagram.colLen_le_of_le (hle r) 0
  have h₅ : arm (t.boundary.diagram r) (0, 0) = a := congrArg Prod.fst hh
  have h₆ : leg (t.boundary.diagram r) (0, 0) = l := congrArg Prod.snd hh
  have ha : a < t.width := by
    rw [width, ← ht.rowLen_output]
    omega
  have hl : l < t.length := by
    by_contra! hl
    have h₇ : (l, 0) ∈ t.boundary.output := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    rw [YoungDiagram.mem_iff_lt_rowLen, ht.rowLen_output] at h₇
    simp [row, List.getElem?_eq_none hl] at h₇
  have hEntry : unitTable.entry (r, 0) (r', 0) = if r' = .output then 0 else 1 := by
    cases r <;> cases r' <;> decide
  simpa [tableEntries, projectionTables, returnFrom, ha, hl, hcells] using hEntry

/-- The theorem on the content rule for the projections computed from the tableaux of a triple and
of the transposed triple. -/
theorem contentRule (hs : s.IsValid) {t' : Filling} (ht' : t'.IsTableau)
    (h : t'.boundary = t.boundary.transpose) :
    let T := t.boundary
    let S := contentSelection T (tableEntries (projectionTables s t))
    let S' := contentSelection T.transpose (tableEntries (projectionTables s t'))
    Macdonald.stableStructureCoeff T.left T.right T.output = T.selectedCellProduct S ∧
      ∀ c ∈ T.taggedCells, (T.transpose = T ∧ content c = 0 → c ∉ S) ∧
        (¬ (T.transpose = T ∧ content c = 0) → (c ∈ S ↔ transposeCell c ∉ S')) :=
  contentSelection_projectionTables descentOrder descentStep contentRank @rowSpace_rowSum hs ht hOne
    ht' h

end Filling.IsTableau

/-! ### The exchange of the inputs -/

section Exchange

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
  {r : ι → Role} {r' : κ → Role} (hr : ∀ i, r' (e i) = .output ↔ r i = .output) (c : κ → ℤ)
include hr

/-- The matrix `K⁻¹` for corresponding cells. -/
private theorem lower_submatrix : lower r (c ∘ e) = (lower r' c).submatrix e e := by
  ext i j
  simp [lower, IsNext, hr, e.surjective.forall]

omit [Fintype ι] [Fintype κ] in
/-- The matrix `K` for corresponding cells. -/
private theorem raise_submatrix : raise r (c ∘ e) = (raise r' c).submatrix e e := by
  ext i j
  simp [raise, hr]

/-- The integers attached to the contents depend only on the contents and on the set of the cells
of the output. -/
private theorem entries_submatrix (P : Matrix κ κ ℤ) :
    entries r (c ∘ e) (P.submatrix e e) = entries r' c P := by
  have h : contents (c ∘ e) = contents c := by
    rw [contents, contents, ← image_image, image_univ_equiv]
  rw [entries, entries, h, lower_submatrix e hr, raise_submatrix e hr, submatrix_mul_equiv,
    submatrix_mul_equiv]
  refine List.map_congr_left fun k _ ↦ ?_
  congr 1
  · exact card_equiv e fun i ↦ by simp
  · exact sum_equiv e (fun i ↦ by simp) fun i _ ↦ rfl

/-- The number of the occupied cells of one content depends only on the contents and on the set of
the cells of the output. -/
private theorem card_occupied_submatrix (hc : ∀ i j, r i = r j → c (e i) = c (e j) → i = j)
    (hc' : ∀ i j, r' i = r' j → c i = c j → i = j) {P : Matrix κ κ ℤ} (h₀ : 0 ≤ trace P)
    (h₁ : trace P ≤ Fintype.card κ) (d d' : List ℤ) (k : ℤ) :
    #{i | c (e i) = k ∧ Occupied r (c ∘ e) d (P.submatrix e e) i} =
      #{i | c i = k ∧ Occupied r' c d' P i} := by
  by_cases hk : ∃ i, c i = k
  · obtain ⟨i, rfl⟩ := hk
    obtain ⟨x, hx, hxi⟩ := exists_entry (r := r') P i
    have hx' := hx
    rw [← entries_submatrix e hr] at hx'
    have hT : trace (P.submatrix e e) = trace P := e.sum_comp fun i ↦ P i i
    have := (card_occupied_content hc d (by rwa [hT]) (by rwa [hT, Fintype.card_congr e]) hx').trans
      (card_occupied_content hc' d' h₀ h₁ hx).symm
    rw [← hxi]
    exact_mod_cast this
  · push Not at hk
    simp [hk]

end Exchange

section Triples

variable {T : DiagramTriple} {P P' : ℕ → ℕ → Cell → Cell → ℤ}

/-- The matrices of the right projections of a triple and of the triple with exchanged inputs
correspond under the exchange. -/
theorem IsProjectionFamily.hookMatrix_swapInputs (h : IsProjectionFamily T P)
    (h' : IsProjectionFamily (swapInputs T) P') (a l : ℕ) :
    hookMatrix T (P a l) a l =
      (hookMatrix (swapInputs T) (P' a l) a l).submatrix (swapCells T a l) (swapCells T a l) := by
  have hE := (h a l).swapCells.unique (rowForm_nondegenerate cellPosition_injective ℂ) (h' a l)
  ext p q
  have := congrFun (LinearMap.congr_fun hE (Pi.single (swapCells T a l q) 1)) (swapCells T a l p)
  have hs : LinearMap.funLeft ℂ ℂ (swapCells T a l) (Pi.single (swapCells T a l q) 1) =
      Pi.single q 1 := funext fun x ↦ by simp [LinearMap.funLeft_apply, Pi.single_apply]
  simpa [LinearEquiv.conj_apply, hs] using this

/-- The number of the occupied cells of one hook and one content does not change if the inputs are
exchanged. -/
theorem IsProjectionFamily.card_occupiedCells_swapInputs (h : IsProjectionFamily T P)
    (h' : IsProjectionFamily (swapInputs T) P') (a l : ℕ) (k : ℤ) :
    #{c ∈ occupiedCells T (P a l) a l | content c = k} =
      #{c ∈ occupiedCells (swapInputs T) (P' a l) a l | content c = k} := by
  have hTrace : Matrix.trace (hookMatrix (swapInputs T) (P' a l) a l) = (Module.finrank ℂ
      (readingSpace ℂ (swapInputs T) (graphTangentSpace (swapInputs T)) a l) : ℤ) := by
    refine Int.cast_injective (α := ℂ) ?_
    rw [Int.cast_natCast, ← (h' a l).trace, Matrix.trace_toLin'_eq]
    simp [Matrix.trace]
  have hle := Submodule.finrank_le
    (readingSpace ℂ (swapInputs T) (graphTangentSpace (swapInputs T)) a l)
  rw [Module.finrank_fintype_fun_eq_card] at hle
  have key := card_occupied_submatrix (swapCells T a l)
    (r := fun c ↦ c.1.1) (r' := fun c ↦ c.1.1)
    (fun ⟨⟨r, c⟩, _⟩ ↦ by cases r <;> simp [swapCells, swapRole])
    (fun c ↦ content c.1) (fun i j hr hc ↦ hookCells_injective i j hr hc) hookCells_injective
    (P := hookMatrix (swapInputs T) (P' a l) a l) (by omega) (by omega)
    (((a : ℤ) - l) :: diagonalTerms T) (((a : ℤ) - l) :: diagonalTerms (swapInputs T)) k
  rw [← h.hookMatrix_swapInputs h' a l] at key
  simp only [occupiedCells, filter_map, card_map, filter_filter, Function.comp_apply,
    and_comm (b := content _ = k)]
  exact key

/-- The signed number of the selected cells of one hook and one content. -/
private theorem card_selected_sub_card_selected (P : ℕ → ℕ → Cell → Cell → ℤ) (a l : ℕ) (k : ℤ) :
    (#{c ∈ hookCells T a l | c ∈ contentSelection T P ∧ c.1 = .output ∧ content c = k} : ℤ) -
        #{c ∈ hookCells T a l | c ∈ contentSelection T P ∧ c.1 ≠ .output ∧ content c = k} =
      #{c ∈ occupiedCells T (P a l) a l | content c = k} -
        #{c ∈ hookCells T a l | c.1 ≠ .output ∧ content c = k} := by
  rw [← inter_eq_right.mpr (occupiedCells_subset T (P a l) a l), ← filter_mem_eq_inter,
    filter_filter]
  simp only [card_filter, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun c hc ↦ ?_
  simp only [mem_contentSelection hc]
  by_cases h₁ : c ∈ occupiedCells T (P a l) a l <;> by_cases h₂ : c.1 = .output <;>
    by_cases h₃ : content c = k <;> simp [h₁, h₂, h₃]

/-- The number of the cells of the inputs of one hook and one content. -/
private theorem card_inputs_swapInputs (a l : ℕ) (k : ℤ) :
    #{c ∈ hookCells T a l | c.1 ≠ .output ∧ content c = k} =
      #{c ∈ hookCells (swapInputs T) a l | c.1 ≠ .output ∧ content c = k} := by
  refine card_equiv (swapRole.prodCongr (.refl _)) fun ⟨r, x⟩ ↦ ?_
  rw [mem_filter, mem_filter, mem_hookCells, mem_hookCells]
  cases r <;> exact and_congr .rfl (and_congr (by simp [swapRole]) .rfl)

/-- The signed number of the selected cells of one hook and one content does not change if the
inputs are exchanged. -/
theorem IsProjectionFamily.card_contentSelection_swapInputs (h : IsProjectionFamily T P)
    (h' : IsProjectionFamily (swapInputs T) P') (a l : ℕ) (k : ℤ) :
    (#{c ∈ hookCells T a l | c ∈ contentSelection T P ∧ c.1 = .output ∧ content c = k} : ℤ) -
        #{c ∈ hookCells T a l | c ∈ contentSelection T P ∧ c.1 ≠ .output ∧ content c = k} =
      #{c ∈ hookCells (swapInputs T) a l | c ∈ contentSelection (swapInputs T) P' ∧
          c.1 = .output ∧ content c = k} -
        #{c ∈ hookCells (swapInputs T) a l | c ∈ contentSelection (swapInputs T) P' ∧
          c.1 ≠ .output ∧ content c = k} := by
  rw [card_selected_sub_card_selected, card_selected_sub_card_selected,
    h.card_occupiedCells_swapInputs h', card_inputs_swapInputs]

end Triples

/-! ### The content rule for a triple of diagrams -/

section Diagrams

variable {T : DiagramTriple} {P P' : ℕ → ℕ → Cell → Cell → ℤ}

/-- The right projections onto the spaces of readings of a triple with coefficient one exist and are
unique, and their matrices have integer entries. -/
theorem existsUnique_rightProjection (hOne : LR.coefficient T.left T.right T.output = 1)
    (a l : ℕ) : ∃! M : Matrix (hookCells T a l) (hookCells T a l) ℤ,
      IsRightProjection (rowForm (cellPosition T) ℂ) (readingSpace ℂ T (graphTangentSpace T) a l)
        (Matrix.toLin' (M.map (Int.cast : ℤ → ℂ))) := by
  obtain ⟨t, ⟨ht, rfl⟩, -⟩ := (Filling.coefficient_eq_one_iff T).mp hOne
  have h := ht.isProjectionFamily hOne fastRule_isValid a l
  exact ⟨_, h, fun M hM ↦ Matrix.map_injective (Int.cast_injective (α := ℂ))
    (Matrix.toLin'.injective (hM.unique (rowForm_nondegenerate cellPosition_injective ℂ) h))⟩

/-- The right projections of a triple determine the cells selected by the content rule. -/
theorem IsProjectionFamily.contentSelection_eq (h : IsProjectionFamily T P)
    (h' : IsProjectionFamily T P') : contentSelection T P = contentSelection T P' := by
  refine filter_congr fun c _ ↦ ?_
  dsimp only
  rw [occupiedCells, occupiedCells, h.hookMatrix_eq h']

open Classical in
/-- The tableau of a triple of diagrams with coefficient one. -/
def tableau (T : DiagramTriple) : Filling :=
  if h : ∃ t : Filling, t.IsTableau ∧ t.boundary = T then h.choose else []

/-- The filling `tableau T` is a tableau with the boundary `T`. -/
theorem tableau_spec (hOne : LR.coefficient T.left T.right T.output = 1) :
    (tableau T).IsTableau ∧ (tableau T).boundary = T := by
  have h := ((Filling.coefficient_eq_one_iff T).mp hOne).exists
  rw [tableau, dite_eq_left h]
  exact h.choose_spec

/-- A tableau whose boundary has the coefficient one is determined by its boundary. -/
theorem tableau_boundary {t : Filling} (ht : t.IsTableau)
    (hOne : LR.coefficient t.boundary.left t.boundary.right t.boundary.output = 1) :
    tableau t.boundary = t :=
  ((Filling.coefficient_eq_one_iff _).mp hOne).unique (tableau_spec hOne) ⟨ht, rfl⟩

/-- The recursion for the tableau of a triple computes its right projections. -/
theorem isProjectionFamily_tableau (hOne : LR.coefficient T.left T.right T.output = 1) :
    IsProjectionFamily T (tableEntries (projectionTables fastRule (tableau T))) := by
  obtain ⟨ht, hT⟩ := tableau_spec hOne
  have := ht.isProjectionFamily (s := fastRule) (by rwa [hT]) fastRule_isValid
  rwa [hT] at this

/-- The cells selected by the content rule for a triple of diagrams with coefficient one. -/
def selectedCells (T : DiagramTriple) : Finset Cell :=
  contentSelection T (tableEntries (projectionTables fastRule (tableau T)))

/-- The selected cells depend only on the triple. They can be computed from the integer matrices of
the right projections in any way. -/
theorem IsProjectionFamily.contentSelection_eq_selectedCells
    (hOne : LR.coefficient T.left T.right T.output = 1) (h : IsProjectionFamily T P) :
    contentSelection T P = selectedCells T :=
  h.contentSelection_eq (isProjectionFamily_tableau hOne)

/-- The selected cells can be computed from the tableau with all valid choices in the recursion. -/
theorem contentSelection_eq_selectedCells {t : Filling} {s : InsertionRule} (ht : t.IsTableau)
    (hOne : LR.coefficient t.boundary.left t.boundary.right t.boundary.output = 1)
    (hs : s.IsValid) :
    contentSelection t.boundary (tableEntries (projectionTables s t)) = selectedCells t.boundary :=
  (ht.isProjectionFamily hOne hs).contentSelection_eq_selectedCells hOne

/-- The theorem on the content rule. For a triple of diagrams with coefficient one, the structure
coefficient of the Macdonald polynomials is the product given by the selected cells. A cell is
selected if and only if its transpose is not selected for the transposed triple, except that no
diagonal cell is selected if all three diagrams are self-conjugate. -/
theorem contentRule (hOne : LR.coefficient T.left T.right T.output = 1) :
    Macdonald.stableStructureCoeff T.left T.right T.output =
        T.selectedCellProduct (selectedCells T) ∧
      ∀ c ∈ T.taggedCells, (T.transpose = T ∧ content c = 0 → c ∉ selectedCells T) ∧
        (¬ (T.transpose = T ∧ content c = 0) →
          (c ∈ selectedCells T ↔ transposeCell c ∉ selectedCells T.transpose)) := by
  have hOne' : LR.coefficient T.transpose.left T.transpose.right T.transpose.output = 1 :=
    (LR.coefficient_transpose _ _ _).trans hOne
  obtain ⟨ht, hT⟩ := tableau_spec hOne
  obtain ⟨ht', hT'⟩ := tableau_spec hOne'
  have := ht.contentRule (s := fastRule) (by rwa [hT]) fastRule_isValid ht' (by rw [hT, hT'])
  rwa [hT] at this

/-- If the two inputs are exchanged, then the signed number of the selected cells of every hook and
content does not change. The selected cells themselves need not be exchanged. -/
theorem card_selectedCells_swapInputs (hOne : LR.coefficient T.left T.right T.output = 1)
    (a l : ℕ) (k : ℤ) :
    (#{c ∈ hookCells T a l | c ∈ selectedCells T ∧ c.1 = .output ∧ content c = k} : ℤ) -
        #{c ∈ hookCells T a l | c ∈ selectedCells T ∧ c.1 ≠ .output ∧ content c = k} =
      #{c ∈ hookCells (swapInputs T) a l | c ∈ selectedCells (swapInputs T) ∧
          c.1 = .output ∧ content c = k} -
        #{c ∈ hookCells (swapInputs T) a l | c ∈ selectedCells (swapInputs T) ∧
          c.1 ≠ .output ∧ content c = k} :=
  (isProjectionFamily_tableau hOne).card_contentSelection_swapInputs
    (isProjectionFamily_tableau ((LR.coefficient_comm _ _ _).trans hOne)) a l k

end Diagrams

end QtSelection.ContentRule
