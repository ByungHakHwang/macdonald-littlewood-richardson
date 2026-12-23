import QtSelection.FirstOrder.Stretched
import QtSelection.FirstOrder.UnrestrictedReplication
import QtSelection.Geometry.Replication.ConditionalReplication
import QtSelection.LR.Horn.Spectra.TwoBlockHornComplete
import QtSelection.Macdonald.Pieri.ColumnAssociativity

/-!
# The equal-input example

Two successive vertical Pieri steps compute the coefficient of `(3,3)` in
the square of `P_(2,1)`. Horizontal replication gives the stretched
first-order values.
-/

namespace QtSelection.Examples

open AlgebraicGeometry YoungDiagram _root_.QtSelection.Macdonald

private def rows (w : List ℕ) (h : w.SortedGE) := YoungDiagram.ofRowLens w h

private theorem row_of_rows (w : List ℕ) (h : w.SortedGE) (i : ℕ) :
    (rows w h).rowLen i = w[i]?.getD 0 := by
  by_cases hi : i < w.length
  · rw [getElem?_pos w i hi]
    exact rowLen_ofRowLens ⟨i, hi⟩
  · rw [getElem?_neg w i hi]
    by_contra! hn
    have hm : (i, 0) ∈ rows w h := mem_iff_lt_rowLen.mpr (by simpa using Nat.pos_of_ne_zero hn)
    exact hi (mem_ofRowLens.mp hm).1

private def partition21 := rows [2, 1] (by decide)
private def partition32 := rows [3, 2] (by decide)
private def partition33 := rows [3, 3] (by decide)
private def partition11 := rows [1, 1] (by decide)
private def partition111 := rows [1, 1, 1] (by decide)

private theorem two_rows_col (a b : ℕ) (h : [a, b].SortedGE) (j : ℕ) :
    (rows [a, b] h).colLen j = if j < b then 2 else if j < a then 1 else 0 := by
  set n := (rows [a, b] h).colLen j
  have hba : b ≤ a := by
    simpa [List.sortedGE_iff_pairwise] using h
  have hmem (i : ℕ) : i < n ↔ j < [a,b][i]?.getD 0 := by
    rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen, row_of_rows]
  have h0 := hmem 0
  have h1 := hmem 1
  have h2 := hmem 2
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
    Option.getD_some, Option.getD_none, Nat.not_lt_zero, iff_false] at h0 h1 h2
  split_ifs <;> omega

private theorem col_11 (j : ℕ) :
    partition11.colLen j = if j < 1 then 2 else 0 := by
  rw [partition11, two_rows_col]
  split_ifs <;> simp_all

private theorem col_21 (j : ℕ) :
    partition21.colLen j = if j < 1 then 2 else if j < 2 then 1 else 0 :=
  two_rows_col 2 1 (by decide) j

private theorem col_32 (j : ℕ) :
    partition32.colLen j = if j < 2 then 2 else if j < 3 then 1 else 0 :=
  two_rows_col 3 2 (by decide) j

private theorem col_33 (j : ℕ) :
    partition33.colLen j = if j < 3 then 2 else 0 := by
  rw [partition33, two_rows_col]
  split_ifs <;> simp_all

private theorem row_11 (i : ℕ) :
    partition11.rowLen i = [1, 1][i]?.getD 0 := row_of_rows _ _ _
private theorem row_21 (i : ℕ) :
    partition21.rowLen i = [2, 1][i]?.getD 0 := row_of_rows _ _ _
private theorem row_32 (i : ℕ) :
    partition32.rowLen i = [3, 2][i]?.getD 0 := row_of_rows _ _ _
private theorem row_33 (i : ℕ) :
    partition33.rowLen i = [3, 3][i]?.getD 0 := row_of_rows _ _ _
private theorem row_111 (i : ℕ) :
    partition111.rowLen i = [1, 1, 1][i]?.getD 0 := row_of_rows _ _ _

private theorem column_two : (LR.rowShape 2).transpose = partition11 := by
  ext ⟨i,j⟩
  rw [mem_cells, mem_cells, mem_iff_lt_rowLen, mem_iff_lt_rowLen, rowLen_transpose]
  rw [LR.rowShape_colLen, row_11]
  cases i with
  | zero => simp
  | succ i => cases i <;> simp

private theorem pieri_cells_11_21 : verticalPieriCells partition11 partition21 = ∅ := by
  ext ⟨i,j⟩
  simp only [verticalPieriCells, Finset.mem_filter, Finset.notMem_empty, iff_false, mem_cells,
    mem_iff_lt_rowLen, row_11, row_21, col_11, col_21]
  cases i with
  | zero => simp
  | succ i =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      split_ifs <;> omega
    | succ i => simp

private theorem pieri_cells_21_32 : verticalPieriCells partition21 partition32 = ∅ := by
  ext ⟨i,j⟩
  simp only [verticalPieriCells, Finset.mem_filter, Finset.notMem_empty, iff_false, mem_cells,
    mem_iff_lt_rowLen, row_21, row_32]
  cases i with
  | zero => simp
  | succ i => cases i <;> simp

private theorem pieri_cells_32_33 : verticalPieriCells partition32 partition33 = {(0,2)} := by
  ext ⟨i,j⟩
  rw [verticalPieriCells, Finset.mem_filter, Finset.mem_singleton, mem_cells,
    mem_iff_lt_rowLen, row_32, row_33, col_32, col_33, Prod.mk.injEq]
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.getD_some, true_and]
    split_ifs <;> omega
  | succ i => cases i <;> simp

private theorem column_three : (LR.rowShape 3).transpose = partition111 := by
  ext ⟨i,j⟩
  simp only [mem_cells, mem_iff_lt_rowLen, rowLen_transpose, LR.rowShape_colLen, row_111]
  cases i with
  | zero => simp
  | succ i =>
    cases i with
    | zero => simp
    | succ i =>
      cases i with
      | zero => simp
      | succ i => simp [show ¬ (i + 1 + 1 + 1 < 3) by omega]

private theorem diagram_le_of_rows {D E : YoungDiagram} (h : ∀ i, D.rowLen i ≤ E.rowLen i) :
    D ≤ E := by
  intro ⟨i,j⟩ hc
  exact mem_iff_lt_rowLen.mpr (lt_of_lt_of_le (mem_iff_lt_rowLen.mp hc) (h i))

private theorem lemma_11_21 :
    stableStructureCoeff partition11 (LR.rowShape 1).transpose partition21 = 1 := by
  have hle : partition11 ≤ partition21 := diagram_le_of_rows (fun i ↦ by
    rw [row_11, row_21]
    cases i with
    | zero => decide
    | succ i => cases i <;> simp)
  have hstep (i : ℕ) : partition21.rowLen i ≤ partition11.rowLen i + 1 := by
    rw [row_11, row_21]
    cases i with
    | zero => decide
    | succ i => cases i <;> simp
  rw [stableStructureCoeff_verticalStrip_eq_cellProduct hle hstep (by decide), pieri_cells_11_21]
  exact Finset.prod_empty

private theorem lemma_21_32 :
    stableStructureCoeff partition21 (LR.rowShape 2).transpose partition32 = 1 := by
  have hle : partition21 ≤ partition32 := diagram_le_of_rows (fun i ↦ by
    rw [row_21, row_32]
    cases i with
    | zero => decide
    | succ i => cases i <;> simp)
  have hstep (i : ℕ) : partition32.rowLen i ≤ partition21.rowLen i + 1 := by
    rw [row_21, row_32]
    cases i with
    | zero => decide
    | succ i => cases i <;> simp
  rw [stableStructureCoeff_verticalStrip_eq_cellProduct hle hstep (by decide), pieri_cells_21_32]
  exact Finset.prod_empty

private theorem lemma_32_33 :
    stableStructureCoeff partition32 (LR.rowShape 1).transpose partition33 =
      hookRatio (0, 1) / hookRatio (0, 0) := by
  have hle : partition32 ≤ partition33 := diagram_le_of_rows (fun i ↦ by
    rw [row_32, row_33]
    cases i with
    | zero => decide
    | succ i => cases i <;> simp)
  have hstep (i : ℕ) : partition33.rowLen i ≤ partition32.rowLen i + 1 := by
    rw [row_32, row_33]
    cases i with
    | zero => decide
    | succ i => cases i <;> simp
  rw [stableStructureCoeff_verticalStrip_eq_cellProduct hle hstep (by decide), pieri_cells_32_33,
    Finset.prod_singleton]
  simp [hook, arm, leg, row_32, row_33, col_32, col_33]

private theorem lemma_21_111_33 :
    stableStructureCoeff partition21 partition111 partition33 = 0 := by
  by_contra h
  rw [← column_three] at h
  have hh := (verticalStrip_of_stableStructureCoeff_ne_zero h).2.1 1
  rw [row_21, row_33] at hh
  exact (by decide : ¬ (3 ≤ 1 + 1)) hh

private theorem support_32 {D : YoungDiagram} (hle : D ≤ partition33) (hcard : D.card = 5) :
    D = partition32 := by
  have hcard' : partition33.card = D.card + 1 := by rw [hcard]; decide
  obtain ⟨⟨i,j⟩, hc, hEq, hmax⟩ := cells_predecessor_of_le_of_card_succ hle hcard'
  have hi : i < 2 := by
    have h := mem_iff_lt_colLen.mp (partition33.up_left_mem le_rfl (Nat.zero_le j)
      ((mem_cells _).mp hc))
    simpa [col_33] using h
  have hj : j < 3 := by
    have h := mem_iff_lt_rowLen.mp (partition33.up_left_mem (Nat.zero_le i) le_rfl
      ((mem_cells _).mp hc))
    simpa [row_33] using h
  have he := hmax (1, 2) (by decide) (by omega) (by omega)
  rw [he, show partition33.cells.erase (1, 2) = partition32.cells by decide] at hEq
  exact YoungDiagram.ext hEq.symm

private theorem support_21_or_111 {D : YoungDiagram}
    (hle : (LR.rowShape 2).transpose ≤ D) (hcard : D.card = 2 + 1) :
    D = partition21 ∨ D = partition111 := by
  rcases cells_oneBoxExtension_column hle hcard with h | h
  · exact Or.inr (h.trans column_three)
  · rw [column_two, show insert (0, 1) partition11.cells = partition21.cells by decide] at h
    exact Or.inl (YoungDiagram.ext h)

/-- The two copies of `(2,1)` with output `(3,3)`. -/
def equalInputsExample : DiagramTriple := ⟨partition21, partition21, partition33⟩

/-- The Macdonald coefficient in the equal-input example. -/
theorem equalInputsExample_coeff :
    stableStructureCoeff equalInputsExample.left equalInputsExample.right equalInputsExample.output =
      hookRatio (0, 1) / hookRatio (0, 0) := by
  change stableStructureCoeff partition21 partition21 partition33 = _
  classical
  have hCard : partition33.card = partition21.card + 2 + 1 := by decide
  have hLeft : ∀ D ∈ ({partition32} : Finset YoungDiagram), D.card = partition21.card + 2 := by
    intro D hD
    rw [Finset.mem_singleton.mp hD]
    decide
  have hRight : ∀ D ∈ ({partition21, partition111} : Finset YoungDiagram), D.card = 2 + 1 := by
    intro D hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl <;> decide
  have h := stableStructureCoeff_assoc_columns_sparse partition21 partition33 2 1 hCard
    {partition32} {partition21, partition111} hLeft hRight
    (fun D hd _ _ hDC _ ↦ Finset.mem_singleton.mpr (support_32 hDC hd))
    (fun D hd hle _ ↦ by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using support_21_or_111 hle hd)
  have hNe : partition21 ≠ partition111 := by
    intro h
    have hr := congrArg (fun D : YoungDiagram ↦ D.rowLen 0) h
    rw [row_21, row_111] at hr
    contradiction
  rw [Finset.sum_singleton, Finset.sum_pair hNe,
    lemma_21_32, lemma_32_33, column_two, lemma_11_21, lemma_21_111_33,
    mul_zero, add_zero, one_mul, one_mul] at h
  exact h.symm

/-- The explicit rational expression for the equal-input coefficient. -/
theorem equalInputsExample_coeff_rational :
    stableStructureCoeff equalInputsExample.left equalInputsExample.right equalInputsExample.output =
      (1 - qParameter) * (1 + tParameter) / (1 - qParameter * tParameter) := by
  rw [equalInputsExample_coeff]
  have hq : 1 - qParameter ≠ 0 := by simpa [hookUpper_eq] using hookUpper_ne_zero (0, 0)
  have ht : 1 - tParameter ≠ 0 := by simpa [hookLower_eq] using hookLower_ne_zero (0, 0)
  simp only [hookRatio, hookLower_eq, hookUpper_eq, Nat.reduceAdd, pow_zero, pow_one, one_mul, mul_one]
  field_simp [hq, ht]
  ring

/-- The stretched first-order data in the equal-input example. -/
def equalInputsExamplePhi (r : ℕ) : ℤ :=
  if r = 1 then -1 else if r = 3 then 1 else 0

private theorem equal_height : equalInputsExample.output.colLen 0 = 2 := by
  change partition33.colLen 0 = 2
  simp [col_33]

private noncomputable def equalHookTable : Hook →₀ ℤ :=
  Finsupp.single (0, 1) 1 - Finsupp.single (0, 0) 1

private theorem equal_hook_support :
    equalHookTable.support = {(0, 1), (0, 0)} := by
  ext h
  simp only [equalHookTable, Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_apply,
    Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : h = (0, 1)
  · subst h
    decide
  · by_cases h0 : h = (0, 0)
    · subst h
      decide
    · simp [h1, h0, Ne.symm h1, Ne.symm h0]

private theorem equal_hook_product :
    stableStructureCoeff equalInputsExample.left equalInputsExample.right equalInputsExample.output =
      hookProduct equalHookTable := by
  rw [equalInputsExample_coeff, equalHookTable, hookProduct_sub]
  simp

/-- The equal-input triple has Littlewood–Richardson multiplicity one. -/
theorem equalInputsExample_lr :
    LR.coefficient equalInputsExample.left equalInputsExample.right equalInputsExample.output = 1 :=
  (stableStructureCoeff_hookProduct_of_laurent_factor _ _ _ equalHookTable 1 0 0
    (Or.inl rfl) (by simpa using equal_hook_product)).1

open Geometry.Character Geometry.MonomialChart.Atlas LR.Horn

variable (hFlat : ∀ n (hn : 0 < n), Flat (isospectralToHilbert ℂ hn))
variable (hSocle : punctualOrderedFiberSocleOne ℂ)

include hFlat hSocle in
/-- The certified first-order calculation has the values in the equal-input example. -/
theorem equalInputsExample_firstOrder :
    equalInputsExample.computeStretchedFirstOrder = equalInputsExamplePhi := by
  funext r
  rw [DiagramTriple.computeStretchedFirstOrder_eq, DiagramTriple.stretchedFirstOrder, equal_height]
  let U := equalInputsExample.stretch 2
  change FirstOrder.diagramPhi r U.left U.right U.output = _
  have hRep : stableStructureCoeff U.left U.right U.output = hookProduct (replicateHookTable 2 equalHookTable) :=
    equalInputsExample.stableStructureCoeff_stretch_eq_replicateHookProduct_of_LROne
      hFlat hSocle ressayreSufficiency (by decide) equalInputsExample_lr equalHookTable equal_hook_product
  rw [← FirstOrder.diagramPhiTable_apply, stableStructureCoeff_hookLengthExponents _ _ _ _ hRep,
    hookLengthExponents_replicateHookTable_eq_intervalSum, equal_hook_support,
    Finset.sum_pair (by decide : ((0, 1) : Hook) ≠ (0, 0))]
  simp only [equalHookTable, Finsupp.sub_apply, Finsupp.single_apply, Prod.mk.injEq,
    and_false, Nat.one_ne_zero, Nat.zero_ne_one, ↓reduceIte,
    Nat.mul_zero, Nat.zero_add, Nat.reduceAdd, equalInputsExamplePhi]
  split_ifs <;> omega

end QtSelection.Examples
