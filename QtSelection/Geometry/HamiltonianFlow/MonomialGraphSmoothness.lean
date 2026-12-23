import QtSelection.Geometry.HamiltonianFlow.CornerCodimension
import QtSelection.Geometry.HamiltonianFlow.MonomialGraphCornerFaceBound
import QtSelection.Geometry.HamiltonianFlow.MonomialGraphCornerSeparation

/-!
# Multiplicity-one smoothness from membership and the upper corner face bound
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.HamiltonianFlow

open Character MonomialChart.Atlas Replication RowPolynomials
open LR LR.Horn LR.Hive.Measure.Inflation


/-- The size data indexed by the two input lengths. -/
private abbrev graphSizes (T : DiagramTriple) (h : T.output.card = T.left.card + T.right.card) :
    GraphDiagramSizes T.diagram T.left.card T.right.card :=
  ⟨rfl, rfl, h⟩

local notation "graph(" hL "," hR ")" => globalUnionGraphClosure ℂ hL hR (Nat.add_pos_left hL _)
local notation "ι(" hL "," hR ")" =>
  Scheme.Hom.imageι (globalUnionGraphMap ℂ hL hR (Nat.add_pos_left hL _))
local notation "fd(" T ")" =>
  Module.finrank ℝ (cappedBoundaryDirectionSubmodule (DiagramTriple.left T)
    (DiagramTriple.right T) (DiagramTriple.output T))

/-- Membership of the multiplicity-one monomial triples with positive input
lengths in the schematic union graph. -/
def MonomialGraphContainsLROne : Prop :=
  ∀ (T : DiagramTriple) (hL : 0 < T.left.card) (hR : 0 < T.right.card)
    (h : T.output.card = T.left.card + T.right.card), coefficient T.left T.right T.output = 1 →
      ∃ z : Spec (CommRingCat.of ℂ) ⟶ graph(hL, hR),
        z ≫ ι(hL, hR) = globalGraphMonomialPoint ℂ T.diagram hL hR (graphSizes T h)

/-- The two corner bounds, Hamiltonian separation and support-wise strong
induction prove smoothness for multiplicity one under ordered flatness,
the punctual socle statement, Horn sufficiency and monomial membership. -/
theorem monomialGraphSmooth_of_LROne_of_flat_of_socle
    (hFlat : ∀ n (hn : 0 < n), Flat (isospectralToHilbert ℂ hn))
    (hSocle : punctualOrderedFiberSocleOne ℂ)
    (hCone : ∀ p q, RessayreSufficiency p q)
    (hMember : MonomialGraphContainsLROne)
    (T : DiagramTriple) (hL : 0 < T.left.card) (hR : 0 < T.right.card)
    (h : T.output.card = T.left.card + T.right.card)
    (hOne : coefficient T.left T.right T.output = 1) :
    MonomialGraphSmooth T hL hR h := by
  have separate (U : DiagramTriple) (huL : 0 < U.left.card) (huR : 0 < U.right.card)
      (hu : U.output.card = U.left.card + U.right.card)
      (huOne : coefficient U.left U.right U.output = 1)
      (hSmall : fd(transposedTriple U) + 1 < Module.finrank ℂ
        (tangentFamilySector ℂ U.diagram (-1) 0)) :
      MonomialSeparationStep U huL huR hu := by
    obtain ⟨z, hz⟩ := hMember U huL huR hu huOne
    let : Flat (isospectralToHilbert ℂ huL) := hFlat _ huL
    let : Flat (isospectralToHilbert ℂ huR) := hFlat _ huR
    let : Flat (isospectralToHilbert ℂ (Nat.add_pos_left huL U.right.card)) :=
      hFlat _ _
    apply monomialSeparationStep_of_cornerCodim U huL huR hu hSocle (hCone _ _) z hz
    intro V hV
    have hBound := finrank_complex_upperCorner_le_transposed_cappedFace_of_flat_of_socle
      hFlat hSocle hCone U huL huR hu huOne V hV
    exact lt_of_le_of_lt (Nat.add_le_add_right hBound 1) hSmall
  apply monomialGraphSmooth_of_LROne_of_orientedSeparation ?_ T hL hR h hOne
  intro U huL huR hu huOne
  rcases cornerCodim_or_transpose_of_face_bound U huL huR hu huOne
      fd(transposedTriple U) fd(U) le_rfl le_rfl with hSmall | hSmall
  · exact Or.inl (separate U huL huR hu huOne hSmall)
  · apply Or.inr
    apply separate (transposedTriple U)
    · exact (coefficient_transpose U.left U.right U.output).trans huOne
    · rwa [transposedTriple_transposedTriple]

end QtSelection.Geometry.HamiltonianFlow
