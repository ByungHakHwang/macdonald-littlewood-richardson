import QtSelection.Geometry.RowPolynomial.CornerGraphHornBound
import QtSelection.Geometry.RowPolynomial.HornHiveBoundary

/-!
# Actual horizontal corners and the real hive-boundary face
-/

noncomputable section

open AlgebraicGeometry

namespace QtSelection.Geometry.RowPolynomials

open Character MonomialChart.Atlas Replication QtSelection.LR.Horn

variable (T : DiagramTriple)

local notation "n" => T.left.colLen 0 + T.right.colLen 0

/-- The horizontal corner tangent dimension on the actual union graph is
bounded by the dimension of the real hive-boundary directions. -/
theorem finrank_complex_lowerCorner_le_hiveDirections_of_flat_of_socle
    (hn : 0 < T.left.card) (hm : 0 < T.right.card)
    (hs : T.output.card = T.left.card + T.right.card)
    [Flat (isospectralToHilbert ℂ hn)] [Flat (isospectralToHilbert ℂ hm)]
    [Flat (isospectralToHilbert ℂ (Nat.add_pos_left hn T.right.card))]
    (hSocle : punctualOrderedFiberSocleOne ℂ)
    (hCone : RessayreSufficiency (T.left.colLen 0) (T.right.colLen 0))
    (V : Submodule ℂ (DiagramTangentFamily ℂ T.diagram))
    (hV : ∀ v ∈ V, GlobalGraphTangentLifts ℂ T.diagram hn hm ⟨rfl, rfl, hs⟩ v) :
    Module.finrank ℂ
      (tangentFamilySector ℂ T.diagram (-1) 0 ⊓ V : Submodule ℂ (DiagramTangentFamily ℂ T.diagram)) ≤
      Module.finrank ℝ (Submodule.span ℝ (LR.Cone.twoSidedDirections (LR.Cone.positiveBoundary n)
        (monomialBoundary n T))) := by
  have hBase := (output_height_and_hornBase_of_graphTangentLifts T hn hm hs hSocle V hV).2
  exact (finrank_complex_lowerCorner_le_hornFace_of_flat_of_socle T hn hm hs hSocle V hV).trans
    (finrank_hornFace_le_hiveDirections hCone hBase)

end QtSelection.Geometry.RowPolynomials
