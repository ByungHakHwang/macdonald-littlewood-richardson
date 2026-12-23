import QtSelection.Geometry.RowPolynomial.CornerGraphSectorBound
import QtSelection.Geometry.RowPolynomial.HornBoundaryPresentation

/-!
# The horizontal actual corner bound for the finite Horn presentation
-/

noncomputable section

open AlgebraicGeometry

namespace QtSelection.Geometry.RowPolynomials

open Character MonomialChart.Atlas Replication

variable (T : DiagramTriple)

local notation "n" => T.left.colLen 0 + T.right.colLen 0
local notation "horn" => fun a : HornBoundaryIndex (T.left.colLen 0) (T.right.colLen 0) n ↦
  BoundaryConstraint.toSignedMap (hornBoundaryConstraint le_rfl a) (hornBoundaryFlip a)

/-- A monomial graph tangent subspace supplies the zero deformation, whose
row degrees bound the output height and satisfy the finite Horn conditions. -/
theorem output_height_and_hornBase_of_graphTangentLifts
    (hn : 0 < T.left.card) (hm : 0 < T.right.card)
    (hs : T.output.card = T.left.card + T.right.card)
    [Flat (isospectralToHilbert ℂ hn)] [Flat (isospectralToHilbert ℂ hm)]
    [Flat (isospectralToHilbert ℂ (Nat.add_pos_left hn T.right.card))]
    (hSocle : punctualOrderedFiberSocleOne ℂ)
    (V : Submodule ℂ (DiagramTangentFamily ℂ T.diagram))
    (hV : ∀ v ∈ V, GlobalGraphTangentLifts ℂ T.diagram hn hm ⟨rfl, rfl, hs⟩ v) :
    T.output.colLen 0 ≤ n ∧
      monomialBoundary n T ∈ LR.Cone.halfspaceCone (horn) := by
  let v : CornerTriple ℂ T := 0
  have h0 : cornerTripleFamily ℂ T v ∈ V := by
    rw [show v = 0 from rfl, map_zero]
    exact V.zero_mem
  have hDiv := cornerChart_hornDivisibilities_of_graphTangentLift ℂ T hn hm hs hSocle v (hV _ h0)
  let l := cornerChart T.left v.1
  let r := cornerChart T.right v.2.1
  let o := cornerChart T.output v.2.2
  have hL (i : ℕ) : (l.polynomial i).natDegree = T.left.rowLen i :=
    natDegree_eq_of_reduction (l.monic i) (cornerChart_map_dualResidue _ _ i)
  have hR (i : ℕ) : (r.polynomial i).natDegree = T.right.rowLen i :=
    natDegree_eq_of_reduction (r.monic i) (cornerChart_map_dualResidue _ _ i)
  have hO (i : ℕ) : (o.polynomial i).natDegree = T.output.rowLen i :=
    natDegree_eq_of_reduction (o.monic i) (cornerChart_map_dualResidue _ _ i)
  have hOut := output_colLen_le_of_affine_horn_row_dvd T.left T.right T.output hs l r o hL hR hO hDiv
  have hBase := monomialBoundary_mem_hornHalfspace_of_row_divisibilities T hs le_rfl l r o hL hR hO hDiv
  exact ⟨hOut, hBase⟩

/-- The complex horizontal corner dimension of the actual graph is at most
the real dimension of the active face in the finite two-block Horn cone. -/
theorem finrank_complex_lowerCorner_le_hornFace_of_flat_of_socle
    (hn : 0 < T.left.card) (hm : 0 < T.right.card)
    (hs : T.output.card = T.left.card + T.right.card)
    [Flat (isospectralToHilbert ℂ hn)] [Flat (isospectralToHilbert ℂ hm)]
    [Flat (isospectralToHilbert ℂ (Nat.add_pos_left hn T.right.card))]
    (hSocle : punctualOrderedFiberSocleOne ℂ)
    (V : Submodule ℂ (DiagramTangentFamily ℂ T.diagram))
    (hV : ∀ v ∈ V, GlobalGraphTangentLifts ℂ T.diagram hn hm ⟨rfl, rfl, hs⟩ v) :
    Module.finrank ℂ
      (tangentFamilySector ℂ T.diagram (-1) 0 ⊓ V : Submodule ℂ (DiagramTangentFamily ℂ T.diagram)) ≤
      Module.finrank ℝ (Submodule.span ℝ (LR.Cone.activeFace (horn) (monomialBoundary n T))) := by
  obtain ⟨hOut, hBase⟩ := output_height_and_hornBase_of_graphTangentLifts T hn hm hs hSocle V hV
  exact finrank_complex_lowerCorner_le_activeFace_of_flat_of_socle T hn hm hs hSocle V hV
    (Nat.le_add_right _ _) (Nat.le_add_left _ _) hOut (hornBoundaryConstraint le_rfl) hornBoundaryFlip
    (hornBoundaryConstraint_isHornConstraint le_rfl) hBase

end QtSelection.Geometry.RowPolynomials
