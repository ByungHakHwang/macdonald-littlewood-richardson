import QtSelection.Geometry.HamiltonianFlow.UnionGraphHamiltonianTorus
import QtSelection.Geometry.RowPolynomial.LocalShape
import QtSelection.Geometry.RowPolynomial.CornerBound
import QtSelection.LR.Hive.Semigroup

/-!
# Strong induction through the separated row blocks of the union graph
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.HamiltonianFlow

open LR MonomialChart.Atlas Replication RowPolynomials

/-- A row point with the prescribed diagram degrees, with multiple centres
and positive local Littlewood–Richardson coefficients. -/
structure SeparatedRowTriple (T : DiagramTriple) where
  heightL : ℕ
  heightM : ℕ
  heightN : ℕ
  left : RowPolynomials ℂ heightL
  right : RowPolynomials ℂ heightM
  output : RowPolynomials ℂ heightN
  degreesLeft : left.degreeDiagram = T.left
  degreesRight : right.degreeDiagram = T.right
  degreesOutput : output.degreeDiagram = T.output
  totalProduct : left.rowProduct (Finset.range heightL) * right.rowProduct (Finset.range heightM) =
    output.rowProduct (Finset.range heightN)
  multiple : 1 < (tripleCentres left right output).card
  localPositive : ∀ a ∈ tripleCentres left right output,
    0 < coefficient (left.localShape a) (right.localShape a) (output.localShape a)

namespace SeparatedRowTriple

variable {T : DiagramTriple} (S : SeparatedRowTriple T)

/-- The union of the centres occurring in the three charts. -/
abbrev centres := tripleCentres S.left S.right S.output

/-- The triple of local diagrams obtained by taking root multiplicities. -/
def localTriple (a : ℂ) : DiagramTriple :=
  ⟨S.left.localShape a, S.right.localShape a, S.output.localShape a⟩

private theorem rowSum_localShape_eq_degreeDiagram {height : ℕ} (L : RowPolynomials ℂ height)
    {s : Finset ℂ} (hs : L.centres ⊆ s) : rowSum s L.localShape = L.degreeDiagram := by
  apply YoungDiagram.rowLen_injective
  funext i
  simpa only [rowLen_rowSum, rowLen_degreeDiagram] using
    L.sum_localRowLengths_eq_natDegree hs i (IsAlgClosed.splits _)

/-- Each local output has strictly smaller cardinality than the original output. -/
theorem localOutput_lt (a : ℂ) (ha : a ∈ S.centres) : (S.localTriple a).output.card < T.output.card := by
  rw [← S.degreesOutput, card_degreeDiagram]
  exact card_localShape_lt_length_of_one_lt_card_tripleCentres S.totalProduct
    (fun _ ↦ IsAlgClosed.splits _) S.multiple ha

/-- The local input and output sizes match at every centre. -/
theorem localSizes (a : ℂ) : (S.localTriple a).output.card =
    (S.localTriple a).left.card + (S.localTriple a).right.card :=
  (card_localShape_eq_of_total_rowProduct_eq S.totalProduct a).symm

/-- The local positive LR coefficients are all one when the original coefficient is one. -/
theorem localCoefficient_eq_one (hOne : coefficient T.left T.right T.output = 1)
    (a : ℂ) (ha : a ∈ S.centres) :
    coefficient (S.localTriple a).left (S.localTriple a).right (S.localTriple a).output = 1 := by
  classical
  apply local_coefficient_eq_one_of_rowSum S.centres S.left.localShape S.right.localShape
    S.output.localShape S.localPositive _ ha
  have hLeft : rowSum S.centres S.left.localShape = T.left :=
    (rowSum_localShape_eq_degreeDiagram S.left
      (fun b hb ↦ (mem_tripleCentres b).2 (Or.inl hb))).trans S.degreesLeft
  have hRight : rowSum S.centres S.right.localShape = T.right :=
    (rowSum_localShape_eq_degreeDiagram S.right
      (fun b hb ↦ (mem_tripleCentres b).2 (Or.inr (Or.inl hb)))).trans S.degreesRight
  have hOutput : rowSum S.centres S.output.localShape = T.output :=
    (rowSum_localShape_eq_degreeDiagram S.output
      (fun b hb ↦ (mem_tripleCentres b).2 (Or.inr (Or.inr hb)))).trans S.degreesOutput
  rwa [hLeft, hRight, hOutput]

end SeparatedRowTriple

private theorem tripleGraphDiagramSizes (T : DiagramTriple)
    (hs : T.output.card = T.left.card + T.right.card) : GraphDiagramSizes T.diagram T.left.card T.right.card :=
  ⟨rfl, rfl, hs⟩

/-- The actual monomial point factors through the smooth locus of the union graph. -/
def MonomialGraphSmooth (T : DiagramTriple) (hL : 0 < T.left.card) (hR : 0 < T.right.card)
    (hs : T.output.card = T.left.card + T.right.card) : Prop :=
  let h := Nat.add_pos_left hL T.right.card
  ∃ z : Spec (CommRingCat.of ℂ) ⟶ globalUnionGraphClosure ℂ hL hR h,
    z ≫ (globalUnionGraphMap ℂ hL hR h).imageι =
      globalGraphMonomialPoint ℂ T.diagram hL hR (tripleGraphDiagramSizes T hs) ∧
    z (default : PrimeSpectrum ℂ) ∈ (globalUnionGraphClosureToBase ℂ hL hR h).smoothLocus

/-- The geometric witnesses for the separation step on the native union
closure. The second implication admits zero input lengths as unit factors. -/
def MonomialSeparationStep (T : DiagramTriple) (hL : 0 < T.left.card) (hR : 0 < T.right.card)
    (hs : T.output.card = T.left.card + T.right.card) : Prop :=
  let h := Nat.add_pos_left hL T.right.card
  let Y := globalUnionGraphClosure ℂ hL hR h
  let smooth := (globalUnionGraphClosureToBase ℂ hL hR h).smoothLocus
  ∃ (S : SeparatedRowTriple T) (z₀ z₁ : Spec (CommRingCat.of ℂ) ⟶ Y),
    z₀ ≫ (globalUnionGraphMap ℂ hL hR h).imageι =
      globalGraphMonomialPoint ℂ T.diagram hL hR (tripleGraphDiagramSizes T hs) ∧
    (z₁ (default : PrimeSpectrum ℂ) ∈ smooth → z₀ (default : PrimeSpectrum ℂ) ∈ smooth) ∧
    ((∀ a ∈ S.centres, ∀ hLa hRa, MonomialGraphSmooth (S.localTriple a) hLa hRa (S.localSizes a)) →
      z₁ (default : PrimeSpectrum ℂ) ∈ smooth)

/-- Smoothness of all smaller LR-one triples implies smoothness at a
monomial point admitting a separation step. -/
theorem MonomialSeparationStep.smooth_of_smaller
    {T : DiagramTriple} {hL : 0 < T.left.card} {hR : 0 < T.right.card}
    {hs : T.output.card = T.left.card + T.right.card}
    (step : MonomialSeparationStep T hL hR hs)
    (hOne : coefficient T.left T.right T.output = 1)
    (hSmaller : ∀ (U : DiagramTriple) (hLU : 0 < U.left.card) (hRU : 0 < U.right.card)
      (hsU : U.output.card = U.left.card + U.right.card),
      U.output.card < T.output.card → coefficient U.left U.right U.output = 1 →
        MonomialGraphSmooth U hLU hRU hsU) : MonomialGraphSmooth T hL hR hs := by
  obtain ⟨S, z₀, z₁, hz₀, hFlow, hProduct⟩ := step
  refine ⟨z₀, hz₀, hFlow (hProduct fun a ha hLa hRa ↦ ?_)⟩
  exact hSmaller (S.localTriple a) hLa hRa (S.localSizes a)
    (S.localOutput_lt a ha) (S.localCoefficient_eq_one hOne a ha)

end QtSelection.Geometry.HamiltonianFlow
