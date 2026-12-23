import QtSelection.Geometry.Column.UnionMonomialTranspose
import QtSelection.Geometry.HamiltonianFlow.UnionGraphRowInduction
import QtSelection.Macdonald.Duality.LRConjugation

/-!
# Strong induction allowing either axis for support separation
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.HamiltonianFlow

open LR MonomialChart.Atlas Replication

/-- Simultaneous transposition of the three partitions. -/
def transposedTriple (T : DiagramTriple) : DiagramTriple :=
  ⟨T.left.transpose, T.right.transpose, T.output.transpose⟩

/-- The diagram family of the transposed triple is the pointwise transpose. -/
theorem diagram_transposedTriple (T : DiagramTriple) :
    (fun r ↦ (T.diagram r).transpose) = (transposedTriple T).diagram := by
  funext r
  cases r <;> rfl

@[simp]
theorem transposedTriple_transposedTriple (T : DiagramTriple) : transposedTriple (transposedTriple T) = T := by
  cases T
  simp [transposedTriple]

private theorem transpose_cardLeft (T : DiagramTriple) : (transposedTriple T).left.card = T.left.card :=
  YoungDiagram.card_transpose _

private theorem transpose_cardRight (T : DiagramTriple) : (transposedTriple T).right.card = T.right.card :=
  YoungDiagram.card_transpose _

private theorem transpose_cardOutput (T : DiagramTriple) : (transposedTriple T).output.card = T.output.card :=
  YoungDiagram.card_transpose _

private theorem transpose_cardSum (T : DiagramTriple) (hs : T.output.card = T.left.card + T.right.card) :
    (transposedTriple T).output.card = (transposedTriple T).left.card + (transposedTriple T).right.card := by
  simpa only [transpose_cardLeft, transpose_cardRight, transpose_cardOutput] using hs

private theorem monomialGraphSmooth_of_sized_witness {n m : ℕ} (T : DiagramTriple)
    (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes T.diagram n m)
    (hL : 0 < T.left.card) (hR : 0 < T.right.card) (hs : T.output.card = T.left.card + T.right.card)
    (z : Spec (CommRingCat.of ℂ) ⟶ globalUnionGraphClosure ℂ hn hm (Nat.add_pos_left hn m))
    (hz : z ≫ (globalUnionGraphMap ℂ hn hm (Nat.add_pos_left hn m)).imageι =
      globalGraphMonomialPoint ℂ T.diagram hn hm h)
    (hSmooth : z (default : PrimeSpectrum ℂ) ∈ (globalUnionGraphClosureToBase ℂ hn hm (Nat.add_pos_left hn m)).smoothLocus) :
    MonomialGraphSmooth T hL hR hs := by
  have h₁ : T.left.card = n := h.1
  have h₂ : T.right.card = m := h.2.1
  subst n
  subst m
  exact ⟨z, hz, hSmooth⟩

private theorem monomialGraphSmooth_transpose (T : DiagramTriple)
    (hL : 0 < T.left.card) (hR : 0 < T.right.card) (hs : T.output.card = T.left.card + T.right.card)
    (hL' : 0 < (transposedTriple T).left.card) (hR' : 0 < (transposedTriple T).right.card)
    (hs' : (transposedTriple T).output.card = (transposedTriple T).left.card + (transposedTriple T).right.card)
    (hsmooth : MonomialGraphSmooth T hL hR hs) : MonomialGraphSmooth (transposedTriple T) hL' hR' hs' := by
  let h : GraphDiagramSizes T.diagram T.left.card T.right.card := ⟨rfl, rfl, hs⟩
  obtain ⟨z, hz, hSmooth⟩ := hsmooth
  have hTR : GraphDiagramSizes (transposedTriple T).diagram T.left.card T.right.card :=
    diagram_transposedTriple T ▸ h.transpose T.diagram
  obtain ⟨hz', hSmooth'⟩ := globalGraphMonomialPoint_axisExchange_smooth ℂ T.diagram hL hR h z hz _ hSmooth
  refine monomialGraphSmooth_of_sized_witness (transposedTriple T) hL hR hTR hL' hR' hs'
    (z ≫ coordinateChangeUnionClosure hL hR (planeAxisExchange ℂ)) ?_ hSmooth'
  exact hz'.trans (globalGraphMonomialPoint_eq_of_diagrams ℂ _ hL hR (h.transpose T.diagram) hTR
    (diagram_transposedTriple T))

private theorem monomialGraphSmooth_of_transpose (T : DiagramTriple)
    (hL : 0 < T.left.card) (hR : 0 < T.right.card) (hs : T.output.card = T.left.card + T.right.card)
    (hL' : 0 < (transposedTriple T).left.card) (hR' : 0 < (transposedTriple T).right.card)
    (hs' : (transposedTriple T).output.card = (transposedTriple T).left.card + (transposedTriple T).right.card)
    (hsmooth : MonomialGraphSmooth (transposedTriple T) hL' hR' hs') : MonomialGraphSmooth T hL hR hs := by
  have hTranspose := monomialGraphSmooth_transpose (transposedTriple T) hL' hR' hs'
    ((transpose_cardLeft (transposedTriple T)).symm ▸ hL')
    ((transpose_cardRight (transposedTriple T)).symm ▸ hR')
    (transpose_cardSum (transposedTriple T) hs') hsmooth
  simpa only [transposedTriple_transposedTriple] using hTranspose

/-- The actual LR-one smoothness induction, with the option to interchange
coordinates when only the other corner sector gives a transverse direction. -/
theorem monomialGraphSmooth_of_LROne_of_orientedSeparation
    (hStep : ∀ (T : DiagramTriple) (hL : 0 < T.left.card) (hR : 0 < T.right.card)
      (hs : T.output.card = T.left.card + T.right.card), coefficient T.left T.right T.output = 1 →
      MonomialSeparationStep T hL hR hs ∨ MonomialSeparationStep (transposedTriple T)
        ((transpose_cardLeft T).symm ▸ hL) ((transpose_cardRight T).symm ▸ hR) (transpose_cardSum T hs))
    (T : DiagramTriple) (hL : 0 < T.left.card) (hR : 0 < T.right.card)
    (hs : T.output.card = T.left.card + T.right.card)
    (hOne : coefficient T.left T.right T.output = 1) : MonomialGraphSmooth T hL hR hs := by
  revert hL hR hs hOne
  induction T using WellFounded.induction (measure fun U : DiagramTriple ↦ U.output.card).wf with
  | h T ih =>
    intro hL hR hs hOne
    have promote (U : DiagramTriple) (hLU : 0 < U.left.card) (hRU : 0 < U.right.card)
        (hsU : U.output.card = U.left.card + U.right.card) (hCard : U.output.card = T.output.card)
        (hOneU : coefficient U.left U.right U.output = 1) (step : MonomialSeparationStep U hLU hRU hsU) :
        MonomialGraphSmooth U hLU hRU hsU :=
      step.smooth_of_smaller hOneU fun V hLV hRV hsV hLt hOneV ↦
        ih V (show V.output.card < T.output.card from hCard ▸ hLt) hLV hRV hsV hOneV
    rcases hStep T hL hR hs hOne with step | step
    · exact promote T hL hR hs rfl hOne step
    · apply monomialGraphSmooth_of_transpose T hL hR hs
      apply promote (transposedTriple T) _ _ _ (transpose_cardOutput T) _ step
      exact (coefficient_transpose T.left T.right T.output).trans hOne

end QtSelection.Geometry.HamiltonianFlow
