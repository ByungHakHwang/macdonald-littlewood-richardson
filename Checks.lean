import QtSelection.ContentRule.ContentProjection
import QtSelection.LR.Compute

/-!
# Executable checks

The checks compute Littlewood–Richardson coefficients, count the selections
with prescribed hook exponents, and compare the hook exponents of explicit
selections with given tables.
-/

open QtSelection

private def stanleyTriple : DiagramTriple where
  left := YoungDiagram.ofRowLens [2, 1, 1] (by decide)
  right := YoungDiagram.ofRowLens [2, 1, 1] (by decide)
  output := YoungDiagram.ofRowLens [2, 2, 2, 1, 1] (by decide)

private def stanleyHookExponents : List ((ℕ × ℕ) × ℤ) :=
  [((0, 0), -3), ((0, 1), 2), ((0, 2), 1), ((1, 2), -2), ((1, 3), 1), ((1, 4), 1)]

/-- info: true -/
#guard_msgs in
#eval decide ((stanleyTriple.taggedCells.powerset.filter fun chosen ↦
  stanleyHookExponents.all fun ((a, l), β) ↦
    decide ((stanleyTriple.selectedHookCount chosen .output a l : ℤ) -
      stanleyTriple.selectedHookCount chosen .left a l -
      stanleyTriple.selectedHookCount chosen .right a l = β)).card = 6)

private def matchesHookExponents (T : DiagramTriple) (cells : Finset (Role × (ℕ × ℕ)))
    (expected : List ((ℕ × ℕ) × ℤ)) : Bool :=
  let hooks := (T.taggedCells.image fun p ↦ hook (T.diagram p.1) p.2) ∪ (expected.map Prod.fst).toFinset
  decide (∀ h : ↥hooks,
    let (a, l) := h.val
    (T.selectedHookCount cells .output a l : ℤ) - T.selectedHookCount cells .left a l -
      T.selectedHookCount cells .right a l =
        ((expected.find? fun entry ↦ entry.1 == (a, l)).map Prod.snd).getD 0)

private def equalInputs : DiagramTriple where
  left := YoungDiagram.ofRowLens [2, 1] (by decide)
  right := YoungDiagram.ofRowLens [2, 1] (by decide)
  output := YoungDiagram.ofRowLens [3, 3] (by decide)

/-- The selection in the equal-input example has the hook exponents of
`b(0,0) b(0,1) / b(0,0)^2`. -/
private def equalInputsCells : Finset (Role × (ℕ × ℕ)) :=
  {(.left, (0, 1)), (.right, (0, 1)), (.output, (1, 2)), (.output, (0, 2))}

/-- info: true -/
#guard_msgs in
#eval matchesHookExponents equalInputs equalInputsCells [((0, 0), -1), ((0, 1), 1)]

private def primitiveTriple : DiagramTriple where
  left := YoungDiagram.ofRowLens [5, 4] (by decide)
  right := YoungDiagram.ofRowLens [5, 4] (by decide)
  output := YoungDiagram.ofRowLens [8, 7, 3] (by decide)

/-- The selection of the content rule in the example with outer shape `(8,7,3)`. -/
private def primitiveCells : Finset (Role × (ℕ × ℕ)) :=
  {(.left, (0, 0)), (.left, (1, 0)), (.left, (1, 1)),
    (.right, (0, 0)), (.right, (1, 0)), (.right, (1, 1)),
    (.output, (0, 1)), (.output, (0, 2)), (.output, (0, 5)), (.output, (0, 6)),
    (.output, (1, 2)), (.output, (2, 2))}

/-- info: true -/
#guard_msgs in
#eval decide (LR.computeCoefficient primitiveTriple.left primitiveTriple.right
  primitiveTriple.output = 1)

/-- info: true -/
#guard_msgs in
#eval matchesHookExponents primitiveTriple primitiveCells
  [((0, 0), 1), ((1, 1), 1), ((2, 0), -2), ((2, 1), 1),
    ((3, 0), -2), ((4, 1), -1), ((5, 2), 1), ((6, 2), 1)]

private def nonlocal : DiagramTriple where
  left := YoungDiagram.ofRowLens [3, 3, 2] (by decide)
  right := YoungDiagram.ofRowLens [3, 3, 3, 1] (by decide)
  output := YoungDiagram.ofRowLens [5, 5, 3, 3, 2] (by decide)

private def nonlocalStar : DiagramTriple where
  left := nonlocal.left
  right := nonlocal.right
  output := YoungDiagram.ofRowLens [5, 5, 4, 2, 2] (by decide)

private def lengthSevenCells (T : DiagramTriple) : Finset (Role × (ℕ × ℕ)) :=
  T.taggedCells.filter fun p ↦ (hook (T.diagram p.1) p.2).1 + (hook (T.diagram p.1) p.2).2 + 1 = 7

/-- The sole hook of length seven has the same position, hook and row and column lengths
in both triples in the nonlocality example. -/
theorem nonlocal_localData :
    lengthSevenCells nonlocal = {(.output, (1, 1))} ∧
    lengthSevenCells nonlocalStar = {(.output, (1, 1))} ∧
    hook nonlocal.output (1, 1) = (3, 3) ∧ hook nonlocalStar.output (1, 1) = (3, 3) ∧
    nonlocal.output.rowLen 1 = 5 ∧ nonlocalStar.output.rowLen 1 = 5 ∧
    nonlocal.output.colLen 1 = 5 ∧ nonlocalStar.output.colLen 1 = 5 :=
  by
    simp only [lengthSevenCells, hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
    decide

/-- info: true -/
#guard_msgs in
#eval decide (LR.computeCoefficient nonlocal.right nonlocal.left nonlocal.output = 1 ∧
  LR.computeCoefficient nonlocalStar.right nonlocalStar.left nonlocalStar.output = 1)

/-! ### The content rule -/

/-- The matrix of the projection for the hook `(0,0)` in the equal-input example. -/
private def equalInputsProjection (u s : ContentRule.Cell) : ℤ :=
  let cells : List ContentRule.Cell :=
    [(.left, (0, 1)), (.left, (1, 0)), (.right, (0, 1)), (.right, (1, 0)), (.output, (1, 2))]
  let columns : List (List ℤ) :=
    [[1, 0, 1, 0, 1], [1, 1, 0, 0, 1], [1, 0, 1, 0, 1], [0, 0, 1, 1, 1], [-1, 0, -1, 0, -1]]
  (columns.getD (cells.idxOf s) []).getD (cells.idxOf u) 0

/-- info: true -/
#guard_msgs in
#eval decide (ContentRule.entries (fun s : ContentRule.hookCells equalInputs 0 0 ↦ s.1.1)
  (fun s ↦ ContentRule.content s.1) (ContentRule.hookMatrix equalInputs equalInputsProjection 0 0) =
    [⟨-1, 2, 2⟩, ⟨1, 3, 1⟩])

/-- The occupied cells of hook `(0,0)` in the equal-input example. -/
private def equalInputsOccupied : Finset ContentRule.Cell :=
  {(.left, (1, 0)), (.right, (1, 0)), (.output, (1, 2))}

/-- info: true -/
#guard_msgs in
#eval decide (ContentRule.occupiedCells equalInputs equalInputsProjection 0 0 = equalInputsOccupied)

/-- The two passes for the hook `(0,0)` in the example with outer shape `(8,7,3)`. -/
private def primitiveEntries : List ContentRule.Entry :=
  [⟨0, 1, 3⟩, ⟨2, 2, 2⟩, ⟨4, 2, 2⟩, ⟨5, 1, -2⟩, ⟨7, 1, 0⟩]

/-- info: true -/
#guard_msgs in
#eval decide ((ContentRule.finalValues primitiveEntries).map (·.value) = [1, 2, 2, 0, 0])

/-- The cells selected by the content rule, computed from the tableau. -/
private def computedCells (t : ContentRule.Filling) : Finset ContentRule.Cell :=
  ContentRule.contentSelection t.boundary
    (ContentRule.tableEntries (ContentRule.projectionTables ContentRule.fastRule t))

/-- info: true -/
#guard_msgs in
#eval decide (computedCells [[0, 0, 1], [0, 1, 2]] = equalInputsCells)

/-- info: true -/
#guard_msgs in
#eval decide (computedCells
  [[0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 2, 2], [1, 2, 2]] = primitiveCells)
