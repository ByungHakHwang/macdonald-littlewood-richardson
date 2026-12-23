import QtSelection.Geometry.Character.ActualSmoothMonomialEuler
import QtSelection.Geometry.Replication.EulerBounds

/-!
# The Euler product at a smooth monomial point, for a family of diagrams
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.DiagramTriple

open Geometry.Character Geometry.MonomialChart.Atlas Geometry.Replication QtSelection.Macdonald

variable (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
variable (l : QTField →+* K) (hSocle : punctualOrderedFiberSocleOne K)

include l hSocle in
/-- The actual Euler identity for a family of diagrams indexed by role. -/
theorem stableStructureCoeff_eq_eulerHookProduct_of_actualSmoothFamily {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m)
    [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
    [Flat (isospectralToHilbert K (Nat.add_pos_left hn m))]
    (D : Role → YoungDiagram) (h : GraphDiagramSizes D n m)
    (z : Spec (CommRingCat.of K) ⟶ globalUnionGraphClosure K hn hm (Nat.add_pos_left hn m))
    (hz : z ≫ (globalUnionGraphMap K hn hm (Nat.add_pos_left hn m)).imageι = globalGraphMonomialPoint K D hn hm h)
    (hs : z (default : PrimeSpectrum K) ∈ (globalUnionGraphClosureToBase K hn hm (Nat.add_pos_left hn m)).smoothLocus)
    (V : Submodule K (DiagramTangentFamily K D))
    (hV : ∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts K D hn hm h φ) :
    stableStructureCoeff (D .left) (D .right) (D .output) = hookProduct (eulerHookTable K D V) := by
  let T : DiagramTriple := ⟨D .left, D .right, D .output⟩
  have hT : D = T.diagram := by funext i; cases i <;> rfl
  revert h hz V hV
  rw [hT]
  intro h' hz' V' hV'
  exact (stableStructureCoeff_eq_eulerHookProduct_of_actualSmoothMonomial K T hn hm h' z l hSocle hz' hs V' hV').2

end QtSelection.DiagramTriple
