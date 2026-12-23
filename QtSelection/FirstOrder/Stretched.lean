import QtSelection.FirstOrder.Compute
import QtSelection.FirstOrder.Phi
import QtSelection.TripleStretch

/-!
# First-order data of the stretched triple

The triple is stretched horizontally by the height of its output diagram. The
first-order integers of the stretched triple are computable from the diagrams.
-/

namespace QtSelection.DiagramTriple

/-- The integer first-order sequence of the triple stretched by the output height. -/
noncomputable def stretchedFirstOrder (T : DiagramTriple) (r : ℕ) : ℤ :=
  let stretched := T.stretch (T.output.colLen 0)
  FirstOrder.diagramPhi r stretched.left stretched.right stretched.output

@[simp] theorem stretchedFirstOrder_zero (T : DiagramTriple) : T.stretchedFirstOrder 0 = 0 := by
  simp [stretchedFirstOrder]

theorem stretchedFirstOrder_eq_zero_of_lt (T : DiagramTriple) {r : ℕ}
    (h : T.output.colLen 0 * T.output.card < r) : T.stretchedFirstOrder r = 0 := by
  unfold stretchedFirstOrder
  apply FirstOrder.diagramPhi_eq_zero_of_gt
  simpa [DiagramTriple.stretch] using h

/-- Compute the first-order sequence after stretching by the output height. -/
def computeStretchedFirstOrder (T : DiagramTriple) (r : ℕ) : ℤ :=
  let stretched := T.stretch (T.output.colLen 0)
  FirstOrder.computeDiagramPhi r stretched.left stretched.right stretched.output

@[simp] theorem computeStretchedFirstOrder_eq (T : DiagramTriple) (r : ℕ) :
    T.computeStretchedFirstOrder r = T.stretchedFirstOrder r := by
  simp only [computeStretchedFirstOrder, stretchedFirstOrder, FirstOrder.computeDiagramPhi_eq]

end QtSelection.DiagramTriple
