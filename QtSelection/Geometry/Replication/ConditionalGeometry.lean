import QtSelection.Geometry.Character.MonomialMatchingGraphSupport
import QtSelection.Geometry.Replication.ConditionalSupport

/-!
# Graph support, smoothness, and the tangent formula for the hook exponents
-/

noncomputable section

open AlgebraicGeometry

namespace QtSelection.Geometry.Character

open Replication MonomialChart.Atlas HamiltonianFlow LR.Horn QtSelection.Macdonald


/-- For positive input lengths, the graph support and smoothness criteria and the tangent formula
hold under the Hilbert flatness, punctual socle and Horn hypotheses. -/
theorem monomialGraph_geometry_of_hypotheses
    (hFlat : ∀ n (hn : 0 < n), Flat (isospectralToHilbert ℂ hn))
    (hSocle : punctualOrderedFiberSocleOne ℂ) (hCone : ∀ p q, RessayreSufficiency p q)
    (T : DiagramTriple) (hn : 0 < T.left.card) (hm : 0 < T.right.card)
    (hSize : T.output.card = T.left.card + T.right.card) :
    let hSizes : GraphDiagramSizes T.diagram T.left.card T.right.card := ⟨rfl, rfl, hSize⟩
    let hsum := Nat.add_pos_left hn T.right.card
    let point := (globalGraphMonomialPoint ℂ T.diagram hn hm hSizes) (IsLocalRing.closedPoint ℂ)
    let graph := closure (Set.range (globalUnionGraphMap ℂ hn hm hsum))
    let f := stableStructureCoeff T.left T.right T.output
    (point ∈ graph ↔ 0 < LR.coefficient T.left T.right T.output) ∧
    (point ∈ graph ↔ f ≠ 0) ∧
    (MonomialGraphSmooth T hn hm hSize ↔ LR.coefficient T.left T.right T.output = 1) ∧
    (MonomialGraphSmooth T hn hm hSize →
      ∃ V : Submodule ℂ (DiagramTangentFamily ℂ T.diagram),
        (∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts ℂ T.diagram hn hm hSizes φ) ∧
        ∀ β : Hook →₀ ℤ, f = hookProduct β → ∀ a l : ℕ,
          (lowerHookSectorRank ℂ T.diagram V a l : ℤ) =
            β (a, l) + hookMultiplicity T.left a l + hookMultiplicity T.right a l) := by
  intro hSizes hsum point graph f
  let : Flat (isospectralToHilbert ℂ hn) := hFlat _ hn
  let : Flat (isospectralToHilbert ℂ hm) := hFlat _ hm
  let : Flat (isospectralToHilbert ℂ hsum) := hFlat _ hsum
  have hSupport := monomialGraphMembership_iff_lrCoefficient_pos hSocle T hn hm hSizes (hCone _ _)
  have hCoeff := stableStructureCoeff_ne_zero_iff_lrCoefficient_pos hFlat hSocle hCone T.left T.right T.output
  refine ⟨hSupport, hSupport.trans hCoeff.symm,
    monomialGraphSmooth_iff_lrCoefficient_eq_one hSocle hFlat hCone T hn hm hSize, ?_⟩
  rintro ⟨z, hz, hSmooth⟩
  obtain ⟨V, hV, _, hHook⟩ := stableStructureCoeff_eq_eulerHookProduct_at_actualSmoothMonomial
    ℂ T hn hm hSizes z qtComplexEmbedding hSocle hz hSmooth
  refine ⟨V, hV, fun β hβ a l ↦ ?_⟩
  have hEq := hookProduct_injective (hβ.symm.trans hHook)
  rw [hEq, eulerHookTable_apply, eulerHookExponent, DiagramTriple.diagram_left, DiagramTriple.diagram_right]
  omega

end QtSelection.Geometry.Character
