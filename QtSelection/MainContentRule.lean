import QtSelection.ContentRule.ProjectionTheorem

/-!
# The content rule for Macdonald structure constants

For a triple of diagrams with Littlewood–Richardson coefficient one, the content rule selects
cells of the three diagrams that give the structure constant as a hook product. The rule uses the
integer matrices of the right projections onto the spaces of readings of the tangent vectors of
the union graph.
-/

noncomputable section

namespace QtSelection.MainResults

open _root_.QtSelection.Macdonald

/-- For a triple with coefficient one and every hook `(a, l)`, the right projection onto the space
of the readings of the tangent vectors of the union graph exists, and its matrix has integer
entries. -/
theorem contentProjection (T : DiagramTriple)
    (hOne : LR.coefficient T.left T.right T.output = 1) (a l : ℕ) :
    ∃! M : Matrix (ContentRule.hookCells T a l) (ContentRule.hookCells T a l) ℤ,
      ContentRule.IsRightProjection (ContentRule.rowForm (ContentRule.cellPosition T) ℂ)
        (ContentRule.readingSpace ℂ T (ContentRule.graphTangentSpace T) a l)
        (Matrix.toLin' (M.map (Int.cast : ℤ → ℂ))) :=
  ContentRule.existsUnique_rightProjection hOne a l

/-- The matrices of these projections are computed from the tableau of the triple by a recursion.
The result does not depend on the order in which the operators are inserted. -/
theorem contentProjectionRecursion {t : ContentRule.Filling} (ht : t.IsTableau)
    (hOne : LR.coefficient t.boundary.left t.boundary.right t.boundary.output = 1)
    {s : ContentRule.InsertionRule} (hs : s.IsValid) :
    ContentRule.IsProjectionFamily t.boundary
      (ContentRule.tableEntries (ContentRule.projectionTables s t)) :=
  ht.isProjectionFamily hOne hs

/-- The content rule. For a triple with coefficient one, the cells selected by their contents give
the coefficient as a hook product. A cell is selected if and only if the transposed cell is not
selected for the transposed triple. The only exceptions are the diagonal cells of a triple of
self-conjugate diagrams, which are not selected. -/
theorem contentSelectionRule (T : DiagramTriple)
    (hOne : LR.coefficient T.left T.right T.output = 1) :
    stableStructureCoeff T.left T.right T.output =
        T.selectedCellProduct (ContentRule.selectedCells T) ∧
      ∀ c ∈ T.taggedCells,
        (T.transpose = T ∧ ContentRule.content c = 0 → c ∉ ContentRule.selectedCells T) ∧
        (¬ (T.transpose = T ∧ ContentRule.content c = 0) →
          (c ∈ ContentRule.selectedCells T ↔
            ContentRule.transposeCell c ∉ ContentRule.selectedCells T.transpose)) :=
  ContentRule.contentRule hOne

end QtSelection.MainResults
