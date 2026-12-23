import QtSelection.ContentRule.DualTableau
import QtSelection.ContentRule.ProjectionTables

/-!
# The recursion for the right projections

The right projections onto the spaces of readings of an LR-one triple are computed from its tableau
by recursion. The projections of the duals of the pieces give the right projections onto the row
spaces of the pieces. These operators are inserted one after another into a list, and the members of
the final list give the projections of the tableau. The recursion ends at tableaux with one cell.
All matrices are integer matrices stored as lists, and the recursion can be evaluated.

We prove that the recursion is correct from four statements on the pieces of a tableau, which are
hypotheses here. They are the existence of an order of the pieces `DescentOrder`, the bound
`DescentStep` for the number of pieces of the dual tableau, the inequality `ContentRank` between a
rank and a dimension, and the formula `RowSpaceSum` for the row spaces of a sum of two triples.
The recursion gives the right projections for every order of insertion if the power `m` in the
insertion is at least the number of the rows. The power one suffices for the reverse of a
compatible order, and such an order is computed from the pieces. For the computed projections, the
structure coefficient of the Macdonald polynomials is the product given by the cells that the
content rule selects. Transposition exchanges the selected cells with the other cells, except for
the diagonal cells of three self-conjugate diagrams.
-/

noncomputable section

namespace QtSelection.ContentRule

open Finset Module Filling Geometry Geometry.Replication Geometry.MonomialTangent

/-! ### The statements on the pieces -/

/-- The form `E` of the row lengths of two triples, padded to `N` rows. -/
def pieceForm (N : ℕ) (U V : DiagramTriple) : ℤ :=
  rowForm (rowPosition (N := N)) ℤ (fun p ↦ (U.diagram p.1).rowLen p.2)
    fun p ↦ (V.diagram p.1).rowLen p.2

/-- For a tableau whose triple has Littlewood–Richardson coefficient one, `pieceForm` has the value
one for each piece, and the pieces can be ordered such that it vanishes for a piece and every later
piece that is different from it. -/
def DescentOrder : Prop := ∀ t : Filling, t.IsTableau →
  LR.coefficient t.boundary.left t.boundary.right t.boundary.output = 1 → ∀ N, t.length ≤ N →
    (∀ U ∈ t.pieces, pieceForm N U.boundary U.boundary = 1) ∧
      ∃ L : List Filling, L.Perm t.pieces ∧
        L.Pairwise fun U V ↦ U = V ∨ pieceForm N U.boundary V.boundary = 0

/-- If the tableau of a triple with Littlewood–Richardson coefficient one and more than one cell in
the output has only one piece, then the tableau `t'` of the transposed triple with exchanged inputs
has at least two pieces. -/
def DescentStep : Prop := ∀ t t' : Filling, t.IsTableau → t'.IsTableau →
  LR.coefficient t.boundary.left t.boundary.right t.boundary.output = 1 →
    t'.boundary = swapInputs t.boundary.transpose → 1 < t.boundary.output.card →
      t.pieces.length = 1 → 2 ≤ t'.pieces.length

/-- If `pieceForm` vanishes for two distinct pieces `U` and `V` of a tableau whose triple has
Littlewood–Richardson coefficient one, then the rank of the form `E` on a row space of `U` and a row
space of `V`, both with positive index, is at most the dimension of the intersection of the two
spaces. -/
def ContentRank : Prop := ∀ t : Filling, t.IsTableau →
  LR.coefficient t.boundary.left t.boundary.right t.boundary.output = 1 →
    ∀ U ∈ t.pieces, ∀ V ∈ t.pieces, U ≠ V → ∀ N, t.length ≤ N →
      pieceForm N U.boundary V.boundary = 0 → ∀ l j k, 1 ≤ j → 1 ≤ k →
        let X := rowSpace ℂ U.boundary (graphTangentSpace U.boundary) N l j
        let Y := rowSpace ℂ V.boundary (graphTangentSpace V.boundary) N l k
        finrank ℂ (LinearMap.range ((rowForm (rowPosition (N := N)) ℂ).domRestrict₁₂ X Y)) ≤
          finrank ℂ (X ⊓ Y : Submodule ℂ (Role × Fin N → ℂ))

/-- Let the row lengths of a triple `S` with Littlewood–Richardson coefficient one be the sums of
the row lengths of two triples `U` and `V` with positive coefficients. Then the chain of the row
spaces of `S` is the sum of the chains of the row spaces of `U` and `V`. -/
def RowSpaceSum : Prop := ∀ {S U V : DiagramTriple},
  (∀ r i, (S.diagram r).rowLen i = (U.diagram r).rowLen i + (V.diagram r).rowLen i) →
    0 < LR.coefficient U.left U.right U.output → 0 < LR.coefficient V.left V.right V.output →
      LR.coefficient S.left S.right S.output = 1 → ∀ {N : ℕ},
        (∀ r, (S.diagram r).colLen 0 ≤ N) → ∀ l j : ℕ,
          rowSpace ℂ S (graphTangentSpace S) N l j =
            chainSum (rowSpace ℂ U (graphTangentSpace U) N l)
              (rowSpace ℂ V (graphTangentSpace V) N l) j

/-! ### The recursion -/

section Recursion

/-- The indices `(U,a)` of the operators `Q_{U,a}` for the pieces `U` of a tableau. -/
def operatorIndices (t : Filling) : List (Filling × ℕ) := pieceIndices t.pieces Filling.width

/-- The piece `U` may precede the piece `V` if the two pieces are equal or if `pieceForm` vanishes
for them, where the diagrams are padded to `N` rows. -/
def MayPrecede (N : ℕ) (U V : Filling) : Prop := U = V ∨ pieceForm N U.boundary V.boundary = 0

/-- The number of the rows of the three diagrams of a triple. -/
def rowNumber (T : DiagramTriple) : ℕ := ∑ r, (T.diagram r).colLen 0

/-- The choices in the recursion, namely the order in which the operators of a tableau are inserted
and the power `m` in the insertion `insertTables`. -/
structure InsertionRule where
  /-- The indices of the operators in the order of insertion. -/
  order : Filling → List (Filling × ℕ)
  /-- The power. -/
  power : Filling → ℕ

/-- All operators are inserted. Either the power is at least the number of the rows, or it is
positive and the operators are inserted in the reverse of an order in which every piece may precede
all later ones in the sense of `MayPrecede`. -/
def InsertionRule.IsValid (s : InsertionRule) : Prop := ∀ t : Filling, t.IsTableau →
  LR.coefficient t.boundary.left t.boundary.right t.boundary.output = 1 →
    (s.order t).Perm (operatorIndices t) ∧ (rowNumber t.boundary ≤ s.power t ∨ s.power t ≠ 0 ∧
      (s.order t).reverse.Pairwise fun x y ↦ MayPrecede t.length x.1 y.1)

/-- The rule that inserts the operators piece by piece, with the number of the rows as the power. -/
def defaultRule : InsertionRule := ⟨operatorIndices, fun t ↦ rowNumber t.boundary⟩

/-- The matrix that maps every vector to the vector with all values equal to the value at the input
cell, for a triple whose output has one cell. -/
def unitTable : Table := store (N := 1) (.of fun _ q ↦ if q.1 = .output then 0 else 1)

/-- The matrix `ρ R_a ι` of a tableau, where `Rs` is the list of the operators `R_a`. If there is
at most one cell, the matrix is given directly. -/
def returnFrom (t : Filling) (a l : ℕ) (Rs : List Table) : Table :=
  if t.cells.length ≤ 1 then unitTable else returnTable t.boundary t.length a l (Rs.getD a [])

/-- The list of the operators `R_a` of a tableau at the leg `l`. The first argument bounds the depth
of the recursion. -/
def operatorList (s : InsertionRule) : ℕ → Filling → ℕ → List Table
  | 0, _, _ => []
  | n + 1, t, l => if t.cells.length ≤ 1 then [] else
      insertTables t.length (s.power t) ((s.order t).map fun x ↦ stageTable x.1.boundary t.length
        x.2 l (returnFrom x.1.dual l x.2 (operatorList s n x.1.dual x.2)))

/-- A bound for the depth of the recursion. -/
def depth (t : Filling) : ℕ := 2 * t.cells.length + 1

/-- The stored matrix of the right projection of a tableau at the hook `(a,l)`. -/
def projectionTable (s : InsertionRule) (t : Filling) (a l : ℕ) : Table :=
  returnFrom t a l (operatorList s (depth t) t l)

/-- The stored matrices of the right projections of a tableau. The entry with index `a` of the list
with index `l` belongs to the hook `(a,l)`. -/
def projectionTables (s : InsertionRule) (t : Filling) : List (List Table) :=
  (List.range t.length).map fun l ↦
    let Rs := operatorList s (depth t) t l
    (List.range t.width).map fun a ↦ returnFrom t a l Rs

/-- The entries of the stored matrices as a family of matrices indexed by cells. -/
def tableEntries (D : List (List Table)) (a l : ℕ) (s t : Cell) : ℤ :=
  ((D.getD l []).getD a []).entry (s.1, s.2.1) (t.1, t.2.1)

end Recursion

/-! ### Row lengths and hooks of a tableau -/

section Boundary

private theorem colLen_boundary_le (t : Filling) (r : Role) :
    (t.boundary.diagram r).colLen 0 ≤ t.length := by
  by_contra! h
  have := (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr h)
  cases r <;> simp [DiagramTriple.diagram, Filling.boundary, shape] at this

private theorem rowLen_boundary_le {t : Filling} (ht : t.IsTableau) (r : Role) (i : ℕ) :
    (t.boundary.diagram r).rowLen i ≤ t.width := by
  have h (D E : YoungDiagram) (h : LR.coefficient D E t.boundary.output ≠ 0) :
      D ≤ t.boundary.output := not_not.mp fun hD ↦ h (LR.coefficient_eq_zero_of_not_le hD)
  have hr : t.boundary.diagram r ≤ t.boundary.output := by
    cases r
    · exact h _ _ ht.coefficient_pos.ne'
    · exact h _ _ ((LR.coefficient_comm _ _ _).trans_ne ht.coefficient_pos.ne')
    · exact le_rfl
  rw [width, ← ht.rowLen_output]
  exact (YoungDiagram.rowLen_le_of_le hr i).trans (t.boundary.output.rowLen_anti 0 i i.zero_le)

private theorem isEmpty_hookCells {t : Filling} (ht : t.IsTableau) {a l : ℕ}
    (h : t.width ≤ a ∨ t.length ≤ l) : IsEmpty (hookCells t.boundary a l) := by
  refine ⟨fun ⟨⟨r, i, j⟩, hx⟩ ↦ ?_⟩
  obtain ⟨hc, hx⟩ := mem_hookCells.mp hx
  have h₁ : arm _ (i, j) + (j + 1) = (t.boundary.diagram r).rowLen i := arm_add_column hc
  have h₂ : leg _ (i, j) + (i + 1) = (t.boundary.diagram r).colLen j := leg_add_row hc
  have h₃ : arm (t.boundary.diagram r) (i, j) = a := congrArg Prod.fst hx
  have h₄ : leg (t.boundary.diagram r) (i, j) = l := congrArg Prod.snd hx
  have h₅ := rowLen_boundary_le ht r i
  have h₆ := ((t.boundary.diagram r).colLen_anti 0 j j.zero_le).trans (colLen_boundary_le t r)
  omega

end Boundary

/-! ### The row spaces of the pieces -/

section Pieces

private theorem eq_of_rowLen {S T : DiagramTriple}
    (h : ∀ r i, (S.diagram r).rowLen i = (T.diagram r).rowLen i) : S = T :=
  have h (r) : S.diagram r = T.diagram r := YoungDiagram.rowLen_injective (funext (h r))
  congr (congr (congrArg DiagramTriple.mk (h .left)) (h .right)) (h .output)

variable {t : Filling}

private theorem length_restrict_le (p : ℕ × ℕ → Prop) [DecidablePred p] :
    (t.restrict p).length ≤ t.length :=
  (List.length_filter_le _ _).trans (by simp)

private theorem rowSpace_eq_bot {T : DiagramTriple} {N a l : ℕ}
    (hN : ∀ r, (T.diagram r).colLen 0 ≤ N) (h : ∀ r i, (T.diagram r).rowLen i ≤ a) :
    rowSpace ℂ T (graphTangentSpace T) N l (a + 1) = ⊥ := by
  refine eq_bot_iff.mpr fun w hw ↦ funext fun p ↦ ?_
  refine ((mem_rowSpace_iff ℂ _ hN).mp hw).1.2 p fun i _ hi ↦ ?_
  exact absurd (hi.trans_le (Nat.sub_le _ _)) (h p.1 i).not_gt

private theorem filter_components {A L : List (List (ℕ × ℕ))} (h : t.components = A ++ L) :
    (t.components.filter fun C ↦ decide (∀ c ∈ C, c ∈ L.flatten)) = L := by
  have hn := t.flatten_components_perm.nodup_iff.mpr nodup_cells
  rw [h, List.flatten_append, List.nodup_append'] at hn
  have h₁ : (L.filter fun C ↦ decide (∀ c ∈ C, c ∈ L.flatten)) = L :=
    List.filter_eq_self.mpr fun C hC ↦ decide_eq_true fun c hc ↦ List.mem_flatten_of_mem hC hc
  rw [h, List.filter_append, h₁, List.append_left_eq_self, List.filter_eq_nil_iff]
  intro C hC hc
  obtain ⟨c, hcC⟩ := List.exists_mem_of_ne_nil C fun h' ↦
    t.nil_notMem_components (h ▸ h' ▸ List.mem_append_left _ hC)
  exact hn.2.2 (List.mem_flatten_of_mem hC hcC) (of_decide_eq_true hc c hcC)

/-- The row spaces of the triple of a tableau, for the diagrams padded to `N` rows. -/
def tableauSpace (N l : ℕ) (U : Filling) : ℕ → Submodule ℂ (Role × Fin N → ℂ) :=
  rowSpace ℂ U.boundary (graphTangentSpace U.boundary) N l

/-- The row spaces of a tableau are the iterated sum of those of its pieces. -/
theorem tableauSpace_eq_chainSums (hR : RowSpaceSum) (ht : t.IsTableau)
    (hOne : LR.coefficient t.boundary.left t.boundary.right t.boundary.output = 1) (l : ℕ) :
    tableauSpace t.length l t = chainSums (t.pieces.map (tableauSpace t.length l)) := by
  have hN (p : ℕ × ℕ → Prop) [DecidablePred p] (r) :
      ((t.restrict p).boundary.diagram r).colLen 0 ≤ t.length :=
    (colLen_boundary_le _ r).trans (length_restrict_le p)
  have hU {A L} (h : t.components = A ++ L) : t.IsUnion (· ∈ L.flatten) := fun e he ↦ by
    simp only [List.mem_flatten]
    exact exists_congr fun C ↦ and_congr_right fun hC ↦
      isUnion_of_mem_components (h ▸ List.mem_append_right _ hC) e he
  have hlen {A L} (h : t.components = A ++ L) (r i) :
      ((t.restrict (· ∈ L.flatten)).boundary.diagram r).rowLen i = (L.map fun C ↦
        ((t.restrict (· ∈ C)).boundary.diagram r).rowLen i).sum := by
    rw [ht.rowLen_boundary_restrict (hU h), filter_components h]
  suffices ∀ A L, t.components = A ++ L → ∀ j,
      tableauSpace t.length l (t.restrict (· ∈ L.flatten)) j =
        chainSums (L.map fun C ↦ tableauSpace t.length l (t.restrict (· ∈ C))) j by
    have hb : (t.restrict (· ∈ t.components.flatten)).boundary = t.boundary :=
      eq_of_rowLen fun r i ↦ by
        rw [hlen (List.nil_append _).symm, ht.rowLen_boundary, pieces, List.map_map]
        rfl
    refine funext fun j ↦ ?_
    have := this [] t.components rfl j
    rw [tableauSpace, hb] at this
    rw [tableauSpace, this, pieces, List.map_map]
    rfl
  intro A L
  induction L generalizing A with
  | nil =>
    intro h j
    cases j with
    | zero => exact rowSpace_zero ..
    | succ j => exact rowSpace_eq_bot (hN _) fun r i ↦ (hlen h r i).trans_le (Nat.zero_le j)
  | cons C L ih =>
    intro h j
    have hL := h.trans (List.append_cons ..)
    have hC := isUnion_of_mem_components (h ▸ List.mem_append_right A List.mem_cons_self)
    rw [List.map_cons, chainSums_cons, ← funext (ih _ hL)]
    refine hR (fun r i ↦ ?_) ?_ ?_ (ht.coefficient_restrict_eq_one hOne (hU h)) (hN _) l j
    · rw [hlen h, hlen hL, List.map_cons, List.sum_cons]
    · rw [ht.coefficient_restrict_eq_one hOne hC]
      exact Nat.one_pos
    · rw [ht.coefficient_restrict_eq_one hOne (hU hL)]
      exact Nat.one_pos

end Pieces

/-! ### The insertion of the operators -/

section Step

variable {t : Filling}

private theorem pairwise_operatorIndices {N : ℕ} {L : List Filling}
    (h : L.Pairwise (MayPrecede N)) :
    (pieceIndices L Filling.width).Pairwise fun x y ↦ MayPrecede N x.1 y.1 := by
  refine List.pairwise_flatMap.mpr ⟨fun U _ ↦ List.pairwise_map.mpr
    (List.pairwise_of_forall fun _ _ ↦ .inl rfl), h.imp fun h x hx y hy ↦ ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
  exact h

private theorem width_eq (ht : t.IsTableau) : t.width = t.boundary.output.rowLen 0 :=
  (ht.rowLen_output 0).symm

private theorem length_operatorIndices (ht : t.IsTableau) :
    (operatorIndices t).length = t.width := by
  rw [width_eq ht, ← DiagramTriple.diagram_output, ht.rowLen_boundary, operatorIndices,
    pieceIndices, List.length_flatMap]
  refine congrArg List.sum (List.map_congr_left fun U hU ↦ ?_)
  simpa using width_eq (ht.of_mem_pieces hU)

private theorem mem_operatorIndices {x : Filling × ℕ} (hx : x ∈ operatorIndices t) :
    x.1 ∈ t.pieces := by
  obtain ⟨U, hU, h⟩ := List.mem_flatMap.mp hx
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp h
  exact hU

private theorem length_le_of_mem_pieces {U : Filling} (hU : U ∈ t.pieces) :
    U.length ≤ t.length := by
  obtain ⟨C, -, rfl⟩ := List.mem_map.mp hU
  exact length_restrict_le _

/-- The vectors whose values at the padded rows are zero. -/
private def rowVectors (T : DiagramTriple) (N : ℕ) : Submodule ℂ (Role × Fin N → ℂ) where
  carrier := {w | ∀ p : Role × Fin N, (T.diagram p.1).colLen 0 ≤ p.2 → w p = 0}
  zero_mem' _ _ := rfl
  add_mem' hv hw p hp := by rw [Pi.add_apply, hv p hp, hw p hp, add_zero]
  smul_mem' c _ hw p hp := by rw [Pi.smul_apply, hw p hp, smul_zero]

private theorem finrank_rowVectors_le (T : DiagramTriple) (N : ℕ) :
    finrank ℂ (rowVectors T N) ≤ rowNumber T := by
  let f : rowVectors T N →ₗ[ℂ] ((r : Role) × Fin ((T.diagram r).colLen 0) → ℂ) :=
    { toFun w x := if h : (x.2 : ℕ) < N then w.1 (x.1, ⟨x.2, h⟩) else 0
      map_add' v w := funext fun x ↦ by dsimp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' c w := funext fun x ↦ by dsimp only [Pi.smul_apply]; split_ifs <;> simp }
  have hf : Function.Injective f := fun v w h ↦ Subtype.ext <| funext fun p ↦ by
    by_cases hp : (p.2 : ℕ) < (T.diagram p.1).colLen 0
    · simpa [f] using congrFun h ⟨p.1, p.2, hp⟩
    · rw [v.2 p (not_lt.mp hp), w.2 p (not_lt.mp hp)]
  refine (LinearMap.finrank_le_finrank_of_injective hf).trans_eq ?_
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma, rowNumber]
  simp only [Fintype.card_fin]

private theorem tableauSpace_one_le (ht : t.IsTableau) {U : Filling} (hU : U ∈ t.pieces) (l : ℕ) :
    tableauSpace t.length l U 1 ≤ rowVectors t.boundary t.length := by
  rintro w ⟨φ, -, hw⟩ p hp
  have ht₀ : (t.boundary.diagram p.1).rowLen p.2 = 0 := by
    by_contra h
    exact (YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h))).not_ge hp
  have h₀ : (U.boundary.diagram p.1).rowLen p.2 = 0 := by
    rw [ht.rowLen_boundary, List.sum_eq_zero_iff] at ht₀
    exact ht₀ _ (List.mem_map.mpr ⟨U, hU, rfl⟩)
  rw [hw p (by omega)]
  exact rowReading_of_not_eligible _ _ _ _ _ fun h ↦ by have := h.1; omega

private theorem rowNumber_ne_zero (h : 0 < t.width) (ht : t.IsTableau) :
    rowNumber t.boundary ≠ 0 := by
  have h₁ : 0 < (t.boundary.diagram .output).colLen 0 :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr
      (h.trans_eq (ht.rowLen_output 0).symm))
  exact (h₁.trans_le (Finset.single_le_sum (f := fun r ↦ (t.boundary.diagram r).colLen 0)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ Role.output))).ne'

/-- The operators are the right projections onto the row spaces of the pieces. -/
def IsOperatorFamily (t : Filling) (l : ℕ) (Q : Filling × ℕ → Table) : Prop :=
  ∀ x ∈ operatorIndices t, IsRightProjection (rowForm (rowPosition (N := t.length)) ℂ)
    (tableauSpace t.length l x.1 (x.2 + 1)) ((Q x).toEnd t.length)

section

variable (ht : t.IsTableau)
  (hOne : LR.coefficient t.boundary.left t.boundary.right t.boundary.output = 1)
include ht hOne

private theorem antitone_tableauSpace {U : Filling} (hU : U ∈ t.pieces) (l : ℕ) :
    Antitone (tableauSpace t.length l U) :=
  antitone_nat_of_succ_le fun _ ↦ rowSpace_succ_le ℂ _ (fun _ hφ ↦
    X_smul_mem_graphTangentSpace (ht.coefficient_eq_one_of_mem_pieces hOne hU) hφ) _

private theorem pairwise_rankOrdered (hC : ContentRank) (l : ℕ) {S : List (Filling × ℕ)}
    (hS : S.Perm (operatorIndices t))
    (h : S.Pairwise fun x y ↦ MayPrecede t.length x.1 y.1) :
    S.Pairwise fun x y ↦ RankOrdered (rowForm (rowPosition (N := t.length)) ℂ)
      (tableauSpace t.length l) x.1 y.1 :=
  h.imp_of_mem fun hx hy h ↦ or_iff_not_imp_left.mpr fun hne j k ↦
    hC t ht hOne _ (mem_operatorIndices (hS.mem_iff.mp hx)) _
      (mem_operatorIndices (hS.mem_iff.mp hy)) hne _ le_rfl (h.resolve_left hne) l j k

private theorem exists_order (hD : DescentOrder) : ∃ S : List (Filling × ℕ),
    S.Perm (operatorIndices t) ∧ S.Pairwise fun x y ↦ MayPrecede t.length x.1 y.1 := by
  obtain ⟨L, hL, hp⟩ := (hD t ht hOne _ le_rfl).2
  exact ⟨_, hL.flatMap_right _, pairwise_operatorIndices hp⟩

variable {l : ℕ} {Q : Filling × ℕ → Table} (hQ : IsOperatorFamily t l Q)
include hQ

/-- An order in which every piece may precede all later ones in the sense of `MayPrecede` gives a
compatible order of the operators. -/
theorem isCompatible_operators (hC : ContentRank) {S : List (Filling × ℕ)}
    (hS : S.Perm (operatorIndices t)) (h : S.Pairwise fun x y ↦ MayPrecede t.length x.1 y.1) :
    IsCompatible (S.map fun x ↦ (Q x).toEnd t.length) :=
  isCompatible_map (Q := fun U a ↦ (Q (U, a)).toEnd t.length)
    (rowForm_nondegenerate rowPosition_injective ℂ)
    (fun _ hx ↦ antitone_tableauSpace ht hOne (mem_operatorIndices (hS.mem_iff.mp hx)) l)
    (fun _ hx ↦ hQ _ (hS.mem_iff.mp hx)) (pairwise_rankOrdered ht hOne hC l hS h)

/-- If the operators of the pieces are inserted in any order, then the operator with index `a` is
the right projection onto the row space of the tableau with index `a + 1`. The power is at least the
number of the rows. -/
theorem isRightProjection_insertTables (hD : DescentOrder) (hC : ContentRank) (hR : RowSpaceSum)
    {S : List (Filling × ℕ)} (hS : S.Perm (operatorIndices t)) {m : ℕ}
    (hm : rowNumber t.boundary ≤ m) {a : ℕ} (ha : a < t.width) :
    IsRightProjection (rowForm (rowPosition (N := t.length)) ℂ) (tableauSpace t.length l t (a + 1))
      (((insertTables t.length m (S.map Q)).getD a []).toEnd t.length) := by
  obtain ⟨S₀, hS₀, h₀⟩ := exists_order ht hOne hD
  have hlen : (insertTables t.length m (S.map Q)).length = S.length := by
    rw [← List.length_map (Table.toEnd t.length), insertTables_map, length_insertProjections]
    simp
  have ha' : a < (insertTables t.length m (S.map Q)).length := by
    rwa [hlen, hS.length_eq, length_operatorIndices ht]
  have hN {U : Filling} (hU : U ∈ t.pieces) (r) : (U.boundary.diagram r).colLen 0 ≤ t.length :=
    (colLen_boundary_le U r).trans (length_le_of_mem_pieces hU)
  have key : insertProjections m (S.map fun x ↦ (Q (x.1, x.2)).toEnd t.length) =
      (insertTables t.length m (S.map Q)).map (Table.toEnd t.length) := by
    rw [insertTables_map, List.map_map]
    rfl
  have := isRightProjection_insertProjections (rowForm_nondegenerate rowPosition_injective ℂ)
    (fun U hU ↦ antitone_tableauSpace ht hOne hU l) (fun U _ ↦ rowSpace_zero ..)
    (fun U hU ↦ rowSpace_eq_bot (hN hU) (rowLen_boundary_le (ht.of_mem_pieces hU)))
    (Q := fun U a ↦ (Q (U, a)).toEnd t.length)
    (fun U hU a ha ↦ hQ (U, a) (List.mem_flatMap.mpr
      ⟨U, hU, List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩⟩))
    (pairwise_rankOrdered ht hOne hC l hS₀ h₀) hS₀ (hS.trans hS₀.symm) (m := m) (a := a)
    (X := rowVectors t.boundary t.length) (fun U hU ↦ tableauSpace_one_le ht hU l)
    ((finrank_rowVectors_le _ _).trans hm)
    ((Nat.pos_of_ne_zero (rowNumber_ne_zero (a.zero_le.trans_lt ha) ht)).trans_le hm).ne'
    (by rw [key, List.length_map]; exact ha')
  rw [tableauSpace_eq_chainSums hR ht hOne, List.getD_eq_getElem _ _ ha']
  simpa only [key, List.getElem_map] using this

/-- If the operators are inserted in the reverse of a compatible order, then the same holds for
every positive power. -/
theorem isRightProjection_insertTables_reverse (hD : DescentOrder) (hC : ContentRank)
    (hR : RowSpaceSum) {S : List (Filling × ℕ)} (hS : S.Perm (operatorIndices t))
    (hc : IsCompatible (S.map fun x ↦ (Q x).toEnd t.length)) {m : ℕ} (hm : m ≠ 0)
    {a : ℕ} (ha : a < t.width) :
    IsRightProjection (rowForm (rowPosition (N := t.length)) ℂ) (tableauSpace t.length l t (a + 1))
      (((insertTables t.length m (S.reverse.map Q)).getD a []).toEnd t.length) := by
  have key {m : ℕ} (hm : m ≠ 0) :
      (insertTables t.length m (S.reverse.map Q)).map (Table.toEnd t.length) =
        insertProjections 1 (S.map fun x ↦ (Q x).toEnd t.length).reverse := by
    rw [insertTables_map, List.map_map, List.map_reverse]
    refine hc.insertProjections_reverse (rowForm_nondegenerate rowPosition_injective ℂ) ?_ hm
    refine List.forall_mem_map.mpr fun x hx ↦ ?_
    have h := hQ x (hS.mem_iff.mp hx)
    exact h.range_eq.symm ▸ h
  have h := isRightProjection_insertTables ht hOne hQ hD hC hR (S.reverse_perm.trans hS)
    (Nat.le_succ (rowNumber t.boundary)) ha
  have hd (Rs : List Table) : (Rs.getD a []).toEnd t.length =
      (Rs.map (Table.toEnd t.length)).getD a (Table.toEnd t.length []) :=
    (List.getD_map ..).symm
  rwa [hd, key (Nat.succ_ne_zero _), ← key hm, ← hd] at h

end

end Step

/-! ### One cell -/

section OneCell

private theorem entry_unitTable (r r' : Role) :
    unitTable.entry (r, 0) (r', 0) = if r' = .output then 0 else 1 := by
  cases r <;> cases r' <;> decide

private theorem isReadingTable_of_isEmpty {T : DiagramTriple} {a l : ℕ} [IsEmpty (hookCells T a l)]
    (A : Table) : IsReadingTable T a l A :=
  ⟨fun _ ↦ (congrArg (· ∈ _) (Subsingleton.elim _ 0)).mpr (zero_mem _),
    fun _ _ ↦ Subsingleton.elim _ _, fun _ _ _ ↦ congrArg _ (Subsingleton.elim _ _)⟩

private theorem mem_graphTangentSpace_empty {D : YoungDiagram} (hOne : LR.coefficient ⊥ D D = 1)
    {φ : DiagramTangentFamily ℂ (DiagramTriple.mk ⊥ D D).diagram} :
    φ ∈ graphTangentSpace ⟨⊥, D, D⟩ ↔ φ .output = φ .right := by
  have hc : (⊥ : YoungDiagram).card = 0 := rfl
  have hs : D.card = (⊥ : YoungDiagram).card + D.card := by rw [hc, zero_add]
  rw [mem_graphTangentSpace hOne]
  refine (exists_prop_of_true hs).trans
    ((hilbertUnionGraphClosure_factor_iff_of_empty (.inl hc) _ _ _).trans ?_)
  rw [AffineFamily.cast_ideal, ← AffineFamily.cast_ideal hc,
    AffineFamily.ideal_eq_top_of_length_zero, top_inf_eq]
  exact ⟨fun h ↦ namedTangentAffineFamily_injective_at_diagram D (AffineFamily.ext h),
    fun h ↦ by rw [h]⟩

private theorem mem_readingSpace_empty {D : YoungDiagram} (hOne : LR.coefficient ⊥ D D = 1)
    {a l : ℕ} {v : hookCells ⟨⊥, D, D⟩ a l → ℂ} :
    v ∈ readingSpace ℂ ⟨⊥, D, D⟩ (graphTangentSpace ⟨⊥, D, D⟩) a l ↔
      ∀ i j h h', v ⟨(.output, i, j), h⟩ = v ⟨(.right, i, j), h'⟩ := by
  constructor
  · rintro ⟨φ, ⟨hφ, -⟩, rfl⟩ i j h h'
    exact congrArg (rowReading ℂ D (a + 1) l · i) ((mem_graphTangentSpace_empty hOne).mp hφ)
  · intro hv
    obtain ⟨φ, hφ, rfl⟩ := exists_cellReading_eq ⟨⊥, D, D⟩ a l ℂ v
    have hφ := (mem_tangentFamilySector ..).mp hφ
    refine ⟨fun | .left => φ .left | .right => φ .right | .output => φ .right,
      ⟨(mem_graphTangentSpace_empty hOne).mpr rfl, (mem_tangentFamilySector ..).mpr ?_⟩,
        funext fun ⟨⟨r, i, j⟩, h⟩ ↦ ?_⟩
    · rintro (_ | _ | _)
      exacts [hφ .left, hφ .right, hφ .right]
    · cases r
      · rfl
      · rfl
      · have h' := mem_hookCells.mp h
        exact (hv i j h (mem_hookCells.mpr ⟨h'.1, h'.2⟩)).symm

private theorem isReadingTable_empty {D : YoungDiagram} (hOne : LR.coefficient ⊥ D D = 1)
    (hD : ∀ c, c ∈ D ↔ c = (0, 0)) (a l : ℕ) : IsReadingTable ⟨⊥, D, D⟩ a l unitTable := by
  by_cases h₀ : hook D (0, 0) = (a, l)
  · let s : hookCells ⟨⊥, D, D⟩ a l :=
      ⟨(.right, 0, 0), mem_hookCells.mpr ⟨(hD _).mpr rfl, h₀⟩⟩
    let u : hookCells ⟨⊥, D, D⟩ a l :=
      ⟨(.output, 0, 0), mem_hookCells.mpr ⟨(hD _).mpr rfl, h₀⟩⟩
    have hsu (x) : x = s ∨ x = u := by
      obtain ⟨⟨r, c⟩, hx⟩ := x
      have hc := (mem_hookCells.mp hx).1
      cases r
      · exact absurd hc (YoungDiagram.notMem_bot _)
      · exact .inl (Subtype.ext (congrArg (Prod.mk _) ((hD c).mp hc)))
      · exact .inr (Subtype.ext (congrArg (Prod.mk _) ((hD c).mp hc)))
    have hne : s ≠ u := fun h ↦ by simpa using congrArg (fun x ↦ x.1.1) h
    have hu : (univ : Finset (hookCells ⟨⊥, D, D⟩ a l)) = {s, u} := by
      ext x
      simpa using hsu x
    have hw (w : hookCells ⟨⊥, D, D⟩ a l → ℂ) : castLin ℂ
        (.of fun s t : hookCells ⟨⊥, D, D⟩ a l ↦
          unitTable.entry (cellPosition _ s) (cellPosition _ t)) w = fun _ ↦ w s := by
      funext x
      rw [castLin_apply, hu, sum_pair hne]
      have h : ∀ y, y = s ∨ y = u → unitTable.entry (cellPosition ⟨⊥, D, D⟩ y) (.right, 0) = 1 ∧
          unitTable.entry (cellPosition ⟨⊥, D, D⟩ y) (.output, 0) = 0 := by
        rintro _ (rfl | rfl) <;> exact ⟨entry_unitTable _ _, entry_unitTable _ _⟩
      have h := h x (hsu x)
      change ((unitTable.entry _ (.right, 0) : ℤ) : ℂ) * _ +
        ((unitTable.entry _ (.output, 0) : ℤ) : ℂ) * _ = _
      simp [h]
    have hv {v} (hv : v ∈ readingSpace ℂ ⟨⊥, D, D⟩ (graphTangentSpace ⟨⊥, D, D⟩) a l) :
        v = fun _ ↦ v s := by
      funext x
      obtain rfl | rfl := hsu x
      exacts [rfl, (mem_readingSpace_empty hOne).mp hv 0 0 u.2 s.2]
    refine ⟨fun w ↦ ?_, fun v h ↦ (hw v).trans (hv h).symm, fun v h w ↦ ?_⟩
    · rw [hw]
      exact (mem_readingSpace_empty hOne).mpr fun _ _ _ _ ↦ rfl
    · have hp (x y) : IsPredecessor (cellPosition ⟨⊥, D, D⟩) x y ↔ x = u ∧ y = s := by
        have hall (p : hookCells ⟨⊥, D, D⟩ a l → Prop) : (∀ k, p k) ↔ p s ∧ p u :=
          ⟨fun h ↦ ⟨h s, h u⟩, fun h k ↦ (hsu k).elim (· ▸ h.1) (· ▸ h.2)⟩
        rw [IsPredecessor, hall]
        obtain rfl | rfl := hsu x <;> obtain rfl | rfl := hsu y <;> simp only [hne, hne.symm] <;>
          simp [Precedes, cellPosition, s, u]
      rw [hw, hv h]
      simp only [rowForm, Matrix.toBilin'_apply, hu, sum_pair hne, Matrix.of_apply, hp]
      simp [hne, hne.symm]
  · have : IsEmpty (hookCells ⟨⊥, D, D⟩ a l) := ⟨fun ⟨⟨r, c⟩, hx⟩ ↦ by
      obtain ⟨hc, hx⟩ := mem_hookCells.mp hx
      cases r
      · exact absurd hc (YoungDiagram.notMem_bot _)
      · exact h₀ ((hD c).mp hc ▸ hx)
      · exact h₀ ((hD c).mp hc ▸ hx)⟩
    exact isReadingTable_of_isEmpty _

/-- The exchange of the inputs for a stored matrix of a right projection. -/
private theorem IsReadingTable.swap {T : DiagramTriple} {a l : ℕ} {A A' : Table}
    (h : IsReadingTable T a l A) (hA : ∀ s t : hookCells T a l,
      A'.entry (swapRole s.1.1, s.1.2.1) (swapRole t.1.1, t.1.2.1) =
        A.entry (cellPosition T s) (cellPosition T t)) : IsReadingTable (swapInputs T) a l A' := by
  rw [IsReadingTable]
  convert h.swapCells using 1
  refine LinearMap.ext fun v ↦ funext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := (swapCells T a l).surjective x
  refine (Fintype.sum_equiv (swapCells T a l) _ _ fun y ↦ ?_).symm
  exact congrArg (fun z : ℤ ↦ (z : ℂ) * v (swapCells T a l y))
    ((congrArg (A.entry · _) (by simp)).trans (hA x y).symm)

/-- If a tableau has at most one cell, then `unitTable` is the matrix of the right projection onto
the space of readings at every hook. -/
private theorem isReadingTable_unitTable {t : Filling} (ht : t.IsTableau)
    (hOne : LR.coefficient t.boundary.left t.boundary.right t.boundary.output = 1)
    (hc : t.cells.length ≤ 1) (a l : ℕ) : IsReadingTable t.boundary a l unitTable := by
  let D := shape (fun _ ↦ 1) 1
  have hD (c) : c ∈ D ↔ c = (0, 0) := by
    rw [← YoungDiagram.mem_cells, show D.cells = {(0, 0)} by decide, mem_singleton]
  have h₁ : boundary [[1]] = ⟨⊥, D, D⟩ :=
    congr (congr (congrArg DiagramTriple.mk (YoungDiagram.ext (by decide)))
      (YoungDiagram.ext (by decide))) (YoungDiagram.ext (by decide))
  have h₀ : boundary [[0]] = swapInputs ⟨⊥, D, D⟩ :=
    congr (congr (congrArg DiagramTriple.mk (YoungDiagram.ext (by decide)))
      (YoungDiagram.ext (by decide))) (YoungDiagram.ext (by decide))
  match t, ht, hOne, hc with
  | [], ht, _, _ =>
    have := isEmpty_hookCells ht (a := a) (l := l) (.inl (Nat.zero_le a))
    exact isReadingTable_of_isEmpty _
  | [] :: _, ht, _, _ => exact absurd rfl (ht.row_ne _ List.mem_cons_self)
  | [[0]], _, hOne, _ =>
    rw [h₀] at hOne ⊢
    exact (isReadingTable_empty ((LR.coefficient_comm _ _ _).trans hOne) hD a l).swap
      fun ⟨⟨r, c⟩, hs⟩ ⟨⟨r', c'⟩, ht⟩ ↦ by
        have key {r c} (h : (r, c) ∈ hookCells ⟨⊥, D, D⟩ a l) : c = (0, 0) := by
          have hc := (mem_hookCells.mp h).1
          cases r
          exacts [absurd hc (YoungDiagram.notMem_bot _), (hD c).mp hc, (hD c).mp hc]
        obtain rfl := key hs
        obtain rfl := key ht
        refine (entry_unitTable _ _).trans (Eq.trans ?_ (entry_unitTable _ _).symm)
        cases r' <;> rfl
  | [[1]], _, hOne, _ =>
    rw [h₁] at hOne ⊢
    exact isReadingTable_empty hOne hD a l
  | [[k + 2]], ht, _, _ =>
    have := ht.lattice 0 k
    simp [row] at this
  | (_ :: _ :: _) :: _, _, _, hc =>
    have := card_le_one.mp ((List.toFinset_card_le _).trans hc) (0, 0)
      (by simp [mem_cells, row]) (0, 1) (by simp [mem_cells, row])
    simp at this
  | (_ :: _) :: (r :: t), ht, _, hc =>
    have hr := List.length_pos_iff.mpr (ht.row_ne r (by simp))
    have := card_le_one.mp ((List.toFinset_card_le _).trans hc) (0, 0)
      (by simp [mem_cells, row]) (1, 0) (by simpa [mem_cells, row] using hr)
    simp at this

end OneCell

/-! ### The number of steps -/

section Depth

variable {t : Filling}

private theorem length_cells (ht : t.IsTableau) : t.cells.length = t.boundary.output.card := by
  rw [← List.toFinset_card_of_nodup nodup_cells]
  refine congrArg Finset.card (ext fun c ↦ ?_)
  rw [List.mem_toFinset, mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    ht.rowLen_output]

private theorem length_cells_dual (ht : t.IsTableau) : t.dual.cells.length = t.cells.length := by
  rw [length_cells ht.dual, ht.boundary_dual, length_cells ht]
  exact YoungDiagram.card_transpose _

private theorem length_cells_eq_sum (t : Filling) {N : ℕ} (hN : t.length ≤ N) :
    t.cells.length = ∑ i ∈ range N, (t.row i).length := by
  rw [← sum_subset (range_subset_range.mpr hN) fun i _ hi ↦ by
    simp [row, List.getElem?_eq_none (not_lt.mp (mem_range.not.mp hi))]]
  rw [cells, List.length_flatMap]
  simp only [List.length_map, List.length_range]
  rfl

private theorem length_cells_pieces (ht : t.IsTableau) :
    t.cells.length = (t.pieces.map fun U ↦ U.cells.length).sum := by
  have h (L : List Filling) : ∑ i ∈ range t.length, (L.map fun U ↦ (U.row i).length).sum =
      (L.map fun U ↦ ∑ i ∈ range t.length, (U.row i).length).sum := by
    induction L with
    | nil => simp
    | cons U L ih => simp [sum_add_distrib, ih]
  rw [length_cells_eq_sum t le_rfl, List.map_congr_left fun U hU ↦
    length_cells_eq_sum U (length_le_of_mem_pieces hU), ← h]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← ht.rowLen_output, ← DiagramTriple.diagram_output, ht.rowLen_boundary]
  exact congrArg List.sum (List.map_congr_left fun U hU ↦ (ht.of_mem_pieces hU).rowLen_output i)

private theorem length_cells_pos {U : Filling} (ht : t.IsTableau) (hU : U ∈ t.pieces) :
    0 < U.cells.length := by
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hU
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil C fun h ↦ t.nil_notMem_components (h ▸ hC)
  have hu := isUnion_of_mem_components hC
  have hct := t.flatten_components_perm.mem_iff.mp (List.mem_flatten_of_mem hC hc)
  have h : t.entry c ∈ (t.restrict (· ∈ C)).row c.1 := by
    rw [ht.row_restrict hu]
    exact List.mem_map.mpr ⟨c.2, List.mem_filter.mpr
      ⟨List.mem_range.mpr (mem_cells.mp hct), decide_eq_true hc⟩, rfl⟩
  exact List.length_pos_of_mem (mem_cells.mpr (show (c.1, 0).2 < _ from List.length_pos_of_mem h))

/-- The number of steps of the recursion that remain for a tableau. -/
private def stepBound (t : Filling) : ℕ :=
  2 * t.cells.length + if t.pieces.length = 1 then 1 else 0

private theorem stepBound_dual_lt (hD : DescentStep) (ht : t.IsTableau)
    (hOne : LR.coefficient t.boundary.left t.boundary.right t.boundary.output = 1)
    (hc : 1 < t.cells.length) {U : Filling} (hU : U ∈ t.pieces) :
    stepBound U.dual < stepBound t := by
  have hUt := ht.of_mem_pieces hU
  have hsum := length_cells_pieces ht
  rw [stepBound, stepBound, length_cells_dual hUt]
  by_cases h₁ : t.pieces.length = 1
  · obtain ⟨V, hV⟩ := List.length_eq_one_iff.mp h₁
    obtain rfl : U = V := by simpa [hV] using hU
    have hb : U.boundary = t.boundary := eq_of_rowLen fun r i ↦ by simp [ht.rowLen_boundary, hV]
    have := hD t U.dual ht hUt.dual hOne (hUt.boundary_dual.trans (by rw [hb]))
      (hc.trans_eq (length_cells ht)) h₁
    rw [hV, List.map_singleton, List.sum_singleton] at hsum
    rw [ite_eq_left h₁, ite_eq_right (by omega)]
    omega
  · have hp := List.perm_cons_erase hU
    obtain ⟨V, hV⟩ := List.exists_mem_of_ne_nil (t.pieces.erase U) fun h ↦ h₁ (by
      rw [hp.length_eq, h]; rfl)
    have h₂ := length_cells_pos ht (hp.mem_iff.mpr (List.mem_cons_of_mem _ hV))
    have h₃ := List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _
      (List.mem_map_of_mem (f := fun U : Filling ↦ U.cells.length) hV)
    rw [(hp.map _).sum_eq, List.map_cons, List.sum_cons] at hsum
    rw [ite_eq_right h₁]
    split_ifs <;> omega

end Depth

/-! ### The projections of a tableau -/

section Projection

variable {t : Filling} {s s' : InsertionRule}

private theorem coefficient_dual (ht : t.IsTableau)
    (hOne : LR.coefficient t.boundary.left t.boundary.right t.boundary.output = 1) :
    LR.coefficient t.dual.boundary.left t.dual.boundary.right t.dual.boundary.output = 1 := by
  rw [ht.boundary_dual]
  exact (LR.coefficient_comm _ _ _).trans ((LR.coefficient_transpose _ _ _).trans hOne)

/-- The right projections determine their matrices. -/
theorem IsProjectionFamily.hookMatrix_eq {T : DiagramTriple} {P P' : ℕ → ℕ → Cell → Cell → ℤ}
    (h : IsProjectionFamily T P) (h' : IsProjectionFamily T P') (a l : ℕ) :
    hookMatrix T (P a l) a l = hookMatrix T (P' a l) a l :=
  Matrix.map_injective (Int.cast_injective (α := ℂ)) (Matrix.toLin'.injective
    ((h a l).unique (rowForm_nondegenerate cellPosition_injective ℂ) (h' a l)))

private theorem isOperatorFamily_stageTable (ht : t.IsTableau)
    (hOne : LR.coefficient t.boundary.left t.boundary.right t.boundary.output = 1) {l : ℕ}
    {P : Filling × ℕ → Table}
    (hP : ∀ x : Filling × ℕ, x.1 ∈ t.pieces → IsReadingTable x.1.dual.boundary l x.2 (P x)) :
    IsOperatorFamily t l fun x ↦ stageTable x.1.boundary t.length x.2 l (P x) := by
  intro x hx
  have hU := mem_operatorIndices hx
  refine isRightProjection_stageTable (ht.coefficient_eq_one_of_mem_pieces hOne hU)
    (fun r ↦ (colLen_boundary_le _ r).trans (length_le_of_mem_pieces hU)) ?_
  rw [← (ht.of_mem_pieces hU).boundary_dual]
  exact hP x hU

variable (hD : DescentOrder) (hD' : DescentStep) (hC : ContentRank) (hR : RowSpaceSum)
include hD hD' hC hR

private theorem isReadingTable_returnFrom (hs : s.IsValid) (n : ℕ) {t : Filling}
    (ht : t.IsTableau)
    (hOne : LR.coefficient t.boundary.left t.boundary.right t.boundary.output = 1)
    (hn : stepBound t ≤ n) (a l : ℕ) :
    IsReadingTable t.boundary a l (returnFrom t a l (operatorList s n t l)) := by
  induction n generalizing t a l with
  | zero =>
    have hc : t.cells.length ≤ 1 := by unfold stepBound at hn; omega
    rw [returnFrom, ite_eq_left hc]
    exact isReadingTable_unitTable ht hOne hc a l
  | succ n ih =>
    by_cases hc : t.cells.length ≤ 1
    · rw [returnFrom, ite_eq_left hc]
      exact isReadingTable_unitTable ht hOne hc a l
    by_cases ha : a < t.width
    · rw [returnFrom, ite_eq_right hc, operatorList, ite_eq_right hc]
      refine isReadingTable_returnTable (colLen_boundary_le t) ?_
      have hQ := isOperatorFamily_stageTable ht hOne (l := l)
        (P := fun x ↦ returnFrom x.1.dual l x.2 (operatorList s n x.1.dual x.2)) fun x hU ↦
          ih (ht.of_mem_pieces hU).dual
            (coefficient_dual (ht.of_mem_pieces hU) (ht.coefficient_eq_one_of_mem_pieces hOne hU))
            (Nat.le_of_lt_succ ((stepBound_dual_lt hD' ht hOne (not_le.mp hc) hU).trans_le hn)) _ _
      obtain ⟨hS, hm | ⟨hm, hp⟩⟩ := hs t ht hOne
      · exact isRightProjection_insertTables ht hOne hQ hD hC hR hS hm ha
      · have hS := (List.reverse_perm _).trans hS
        have := isRightProjection_insertTables_reverse ht hOne hQ hD hC hR hS
          (isCompatible_operators ht hOne hQ hC hS hp) hm ha
        rwa [List.reverse_reverse] at this
    · have := isEmpty_hookCells ht (l := l) (.inl (not_lt.mp ha))
      exact isReadingTable_of_isEmpty _

variable (ht : t.IsTableau)
  (hOne : LR.coefficient t.boundary.left t.boundary.right t.boundary.output = 1)
include ht hOne

/-- The recursion computes the right projections of the tableau of an LR-one triple. -/
theorem isReadingTable_projectionTable (hs : s.IsValid) (a l : ℕ) :
    IsReadingTable t.boundary a l (projectionTable s t a l) :=
  isReadingTable_returnFrom hD hD' hC hR hs _ ht hOne
    (by unfold stepBound depth; split_ifs <;> omega) a l

/-- The recursion computes the family of the right projections of the tableau of an LR-one triple.
In particular these projections exist and have integer entries. -/
theorem isProjectionFamily_projectionTables (hs : s.IsValid) :
    IsProjectionFamily t.boundary (tableEntries (projectionTables s t)) := by
  intro a l
  by_cases h : a < t.width ∧ l < t.length
  · have hE : ((projectionTables s t).getD l []).getD a [] = projectionTable s t a l := by
      simp [projectionTables, projectionTable, h]
    have := isReadingTable_projectionTable hD hD' hC hR ht hOne hs a l
    rwa [← hE] at this
  · have := isEmpty_hookCells ht (a := a) (l := l) (by omega)
    exact isReadingTable_of_isEmpty _

/-- The choices in the recursion do not change the matrices of the projections. -/
theorem hookMatrix_projectionTables (hs : s.IsValid) (hs' : s'.IsValid) (a l : ℕ) :
    hookMatrix t.boundary (tableEntries (projectionTables s t) a l) a l =
      hookMatrix t.boundary (tableEntries (projectionTables s' t) a l) a l :=
  (isProjectionFamily_projectionTables hD hD' hC hR ht hOne hs).hookMatrix_eq
    (isProjectionFamily_projectionTables hD hD' hC hR ht hOne hs') a l

omit hD hD' hC hR ht hOne in
/-- The operators `Q_{U,a}` of a tableau at the leg `l`, computed by the recursion. -/
def operatorTable (s : InsertionRule) (t : Filling) (l : ℕ) (x : Filling × ℕ) : Table :=
  stageTable x.1.boundary t.length x.2 l (projectionTable s x.1.dual l x.2)

/-- The operators `Q_{U,a}` are the right projections onto the row spaces of the pieces. -/
theorem isOperatorFamily_operatorTable (hs : s.IsValid) (l : ℕ) :
    IsOperatorFamily t l (operatorTable s t l) :=
  isOperatorFamily_stageTable ht hOne fun _ hU ↦
    isReadingTable_projectionTable hD hD' hC hR (ht.of_mem_pieces hU).dual
      (coefficient_dual (ht.of_mem_pieces hU) (ht.coefficient_eq_one_of_mem_pieces hOne hU)) hs _ _

omit hD hD' hC hR ht hOne in
/-- The matrix `ρ R_a ι`, where the operators `R_a` are obtained by the insertion of the operators
`Q_{U,a}` in the order `S` with the power `m`. -/
def insertionResult (s : InsertionRule) (t : Filling) (a l m : ℕ) (S : List (Filling × ℕ)) :
    Table :=
  returnTable t.boundary t.length a l
    ((insertTables t.length m (S.map (operatorTable s t l))).getD a [])

/-- For every order of insertion, `ρ R_a ι` is the matrix of the right projection onto the space of
readings if the power is at least the number of the rows. -/
theorem isReadingTable_insertionResult (hs : s.IsValid) {S : List (Filling × ℕ)}
    (hS : S.Perm (operatorIndices t)) {m : ℕ} (hm : rowNumber t.boundary ≤ m)
    (a l : ℕ) :
    IsReadingTable t.boundary a l (insertionResult s t a l m S) := by
  by_cases ha : a < t.width
  · exact isReadingTable_returnTable (colLen_boundary_le t)
      (isRightProjection_insertTables ht hOne (isOperatorFamily_operatorTable hD hD' hC hR ht hOne
        hs l) hD hC hR hS hm ha)
  · have := isEmpty_hookCells ht (l := l) (.inl (not_lt.mp ha))
    exact isReadingTable_of_isEmpty _

/-- An order in which every piece may precede all later ones in the sense of `MayPrecede` gives a
compatible order of the operators `Q_{U,a}`. -/
theorem isCompatible_operatorTable (hs : s.IsValid) {S : List (Filling × ℕ)}
    (hS : S.Perm (operatorIndices t)) (h : S.Pairwise fun x y ↦ MayPrecede t.length x.1 y.1)
    (l : ℕ) : IsCompatible (S.map fun x ↦ (operatorTable s t l x).toEnd t.length) :=
  isCompatible_operators ht hOne (isOperatorFamily_operatorTable hD hD' hC hR ht hOne hs l) hC hS h

/-- If the operators are inserted in the reverse of a compatible order, then `ρ R_a ι` is the matrix
of the right projection onto the space of readings for every positive power, in particular for
`m = 1`. -/
theorem isReadingTable_insertionResult_reverse (hs : s.IsValid) {S : List (Filling × ℕ)}
    (hS : S.Perm (operatorIndices t)) {l : ℕ}
    (hc : IsCompatible (S.map fun x ↦ (operatorTable s t l x).toEnd t.length)) {m : ℕ}
    (hm : m ≠ 0) (a : ℕ) : IsReadingTable t.boundary a l (insertionResult s t a l m S.reverse) := by
  by_cases ha : a < t.width
  · exact isReadingTable_returnTable (colLen_boundary_le t)
      (isRightProjection_insertTables_reverse ht hOne (isOperatorFamily_operatorTable hD hD' hC hR
        ht hOne hs l) hD hC hR hS hc hm ha)
  · have := isEmpty_hookCells ht (l := l) (.inl (not_lt.mp ha))
    exact isReadingTable_of_isEmpty _

end Projection

/-! ### Rules for the recursion -/

section Rules

/-- The rule `defaultRule` is valid. -/
theorem isValid_defaultRule : defaultRule.IsValid := fun _ _ _ ↦ ⟨.refl _, .inl le_rfl⟩

/-- The form `pieceForm` as a sum. -/
def pieceSum (N : ℕ) (U V : DiagramTriple) : ℤ :=
  ∑ p : Role × Fin N, ∑ q : Role × Fin N, (U.diagram p.1).rowLen p.2 *
    ((if p = q then 1 else 0) - if IsPredecessor rowPosition q p then 1 else 0) *
      (V.diagram q.1).rowLen q.2

private theorem pieceSum_eq (N : ℕ) (U V : DiagramTriple) : pieceSum N U V = pieceForm N U V :=
  (Matrix.toBilin'_apply ..).symm

/-- Order the pieces so that `MayPrecede` holds. In each step the last piece is any piece that all
others may precede. The first argument bounds the number of steps. -/
def orderPieces (N : ℕ) : ℕ → List Filling → List Filling
  | 0, L => L
  | n + 1, L => match L.find? fun V ↦ ∀ U ∈ L, U = V ∨ pieceSum N U.boundary V.boundary = 0 with
    | none => L
    | some V => orderPieces N n (L.filter (· ≠ V)) ++ L.filter (· = V)

/-- The rule that inserts the operators in the reverse of the order given by `orderPieces`, with the
power one. -/
def fastRule : InsertionRule :=
  ⟨fun t ↦ (pieceIndices (orderPieces t.length t.pieces.length t.pieces) Filling.width).reverse,
    fun _ ↦ 1⟩

private theorem orderPieces_spec {N n : ℕ} {L L₀ : List Filling} (hn : L.length ≤ n)
    (hL : L₀.Perm L) (h : L₀.Pairwise (MayPrecede N)) :
    (orderPieces N n L).Perm L ∧ (orderPieces N n L).Pairwise (MayPrecede N) := by
  induction n generalizing L L₀ with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hn)
    exact ⟨.refl _, .nil⟩
  | succ n ih =>
    rw [orderPieces]
    split
    case h_1 hV =>
      obtain rfl | hne := eq_or_ne L₀ []
      · exact ⟨.refl _, hL.nil_eq ▸ .nil⟩
      refine absurd (List.find?_eq_none.mp hV _ (hL.mem_iff.mp (List.getLast_mem hne)))
        (not_not.mpr (decide_eq_true fun U hU ↦ ?_))
      rw [pieceSum_eq]
      rw [← List.dropLast_append_getLast hne, List.pairwise_append] at h
      have hU := hL.mem_iff.mpr hU
      rw [← List.dropLast_append_getLast hne, List.mem_append, List.mem_singleton] at hU
      exact hU.elim (fun hU ↦ h.2.2 U hU _ (List.mem_singleton_self _)) .inl
    case h_2 V hV =>
      have hVL := List.mem_of_find?_eq_some hV
      have hV : ∀ U ∈ L, U = V ∨ pieceSum N U.boundary V.boundary = 0 := by
        simpa using List.find?_some hV
      have hlt : (L.filter (· ≠ V)).length < L.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨V, hVL, by simp⟩
      obtain ⟨h₁, h₂⟩ := ih (by omega) (hL.filter (· ≠ V)) (h.filter _)
      constructor
      · refine (h₁.append_right _).trans (List.perm_append_comm.trans ?_)
        simpa using List.filter_append_perm (· = V) L
      · refine List.pairwise_append.mpr ⟨h₂, ?_, fun U hU W hW ↦ ?_⟩
        · exact List.pairwise_of_forall_mem_list fun U hU W hW ↦ .inl (by
            rw [of_decide_eq_true (List.mem_filter.mp hU).2,
              of_decide_eq_true (List.mem_filter.mp hW).2])
        · rw [of_decide_eq_true (List.mem_filter.mp hW).2, MayPrecede, ← pieceSum_eq]
          exact hV U (List.mem_filter.mp (h₁.mem_iff.mp hU)).1

/-- The rule `fastRule` is valid if the pieces have an order as in `DescentOrder`. -/
theorem isValid_fastRule (hD : DescentOrder) : fastRule.IsValid := by
  intro t ht hOne
  obtain ⟨L, hL, h⟩ := (hD t ht hOne _ le_rfl).2
  obtain ⟨h₁, h₂⟩ := orderPieces_spec le_rfl hL h
  refine ⟨(List.reverse_perm _).trans (h₁.flatMap_right _), .inr ⟨one_ne_zero, ?_⟩⟩
  rw [fastRule, List.reverse_reverse]
  exact pairwise_operatorIndices h₂

end Rules

/-! ### The content rule -/

section Rule

variable {t t' : Filling} {s : InsertionRule}
  (hD : DescentOrder) (hD' : DescentStep) (hC : ContentRank) (hR : RowSpaceSum)
include hD hD' hC hR

/-- The right projections of every LR-one triple have integer entries. -/
theorem exists_isProjectionFamily {T : DiagramTriple}
    (hOne : LR.coefficient T.left T.right T.output = 1) : ∃ P, IsProjectionFamily T P := by
  obtain ⟨t, ⟨ht, rfl⟩, -⟩ := (coefficient_eq_one_iff T).mp hOne
  exact ⟨_, isProjectionFamily_projectionTables hD hD' hC hR ht hOne isValid_defaultRule⟩

/-- The theorem on the content rule for the projections that the recursion computes from the
tableaux of an LR-one triple and of the transposed triple. -/
theorem contentSelection_projectionTables (hs : s.IsValid) (ht : t.IsTableau)
    (hOne : LR.coefficient t.boundary.left t.boundary.right t.boundary.output = 1)
    (ht' : t'.IsTableau) (h : t'.boundary = t.boundary.transpose) :
    let T := t.boundary
    let S := contentSelection T (tableEntries (projectionTables s t))
    let S' := contentSelection T.transpose (tableEntries (projectionTables s t'))
    Macdonald.stableStructureCoeff T.left T.right T.output = T.selectedCellProduct S ∧
      ∀ c ∈ T.taggedCells, (T.transpose = T ∧ content c = 0 → c ∉ S) ∧
        (¬ (T.transpose = T ∧ content c = 0) → (c ∈ S ↔ transposeCell c ∉ S')) := by
  classical
  let P (T : DiagramTriple) : ℕ → ℕ → Cell → Cell → ℤ :=
    if h : ∃ t : Filling, t.IsTableau ∧ t.boundary = T then
      tableEntries (projectionTables s h.choose) else 0
  have hP {t : Filling} (ht : t.IsTableau)
      (hOne : LR.coefficient t.boundary.left t.boundary.right t.boundary.output = 1) :
      P t.boundary = tableEntries (projectionTables s t) := by
    have h : ∃ u : Filling, u.IsTableau ∧ u.boundary = t.boundary := ⟨t, ht, rfl⟩
    have hu := ((coefficient_eq_one_iff _).mp hOne).unique h.choose_spec ⟨ht, rfl⟩
    exact (dite_eq_left h).trans (by rw [hu])
  have hOne' : LR.coefficient t'.boundary.left t'.boundary.right t'.boundary.output = 1 := by
    rw [h]
    exact (LR.coefficient_transpose _ _ _).trans hOne
  have h₁ := isProjectionFamily_projectionTables hD hD' hC hR ht hOne hs
  have h₂ := isProjectionFamily_projectionTables hD hD' hC hR ht' hOne' hs
  rw [← hP ht hOne] at h₁
  rw [← hP ht' hOne', h] at h₂
  have := contentSelection_of_projectionFamilies P hOne h₁ h₂
  rwa [← h, hP ht hOne, hP ht' hOne', h] at this

end Rule

end QtSelection.ContentRule
