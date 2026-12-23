import QtSelection.Geometry.HamiltonianFlow.MonomialGraphTransposedCornerBound
import QtSelection.Geometry.RowPolynomial.CornerGraphHiveBound
import QtSelection.LR.Cone.Padding

/-!
# The actual upper corner dimension and the conjugate capped hive face
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.HamiltonianFlow

open Character MonomialChart.Atlas Replication RowPolynomials
open LR LR.Cone LR.Horn LR.Hive.Measure.Inflation


local notation "fd(" T ")" =>
  Module.finrank ℝ (cappedBoundaryDirectionSubmodule (DiagramTriple.left T)
    (DiagramTriple.right T) (DiagramTriple.output T))

/-- At a multiplicity-one point the horizontal corner is bounded by the
dimension of the capped hive boundary face. -/
theorem finrank_complex_lowerCorner_le_cappedFace_of_flat_of_socle
    (T : DiagramTriple) (hL : 0 < T.left.card) (hR : 0 < T.right.card)
    (h : T.output.card = T.left.card + T.right.card)
    [Flat (isospectralToHilbert ℂ hL)] [Flat (isospectralToHilbert ℂ hR)]
    [Flat (isospectralToHilbert ℂ (Nat.add_pos_left hL T.right.card))]
    (hSocle : punctualOrderedFiberSocleOne ℂ)
    (hCone : RessayreSufficiency (T.left.colLen 0) (T.right.colLen 0))
    (hOne : coefficient T.left T.right T.output = 1)
    (V : Submodule ℂ (DiagramTangentFamily ℂ T.diagram))
    (hV : ∀ v ∈ V, GlobalGraphTangentLifts ℂ T.diagram hL hR ⟨rfl, rfl, h⟩ v) :
    Module.finrank ℂ (tangentFamilySector ℂ T.diagram (-1) 0 ⊓ V :
      Submodule ℂ (DiagramTangentFamily ℂ T.diagram)) ≤ fd(T) := by
  let n := T.left.colLen 0 + T.right.colLen 0
  have hOut : T.output.colLen 0 ≤ n :=
    output_height_le_sum_input_heights_of_coefficient_pos (hOne.symm ▸ Nat.one_pos)
  have hPad : fd(T) = Module.finrank ℝ
      (Submodule.span ℝ (twoSidedDirections (positiveBoundary n) (monomialBoundary n T))) :=
    finrank_span_twoSidedDirections_shapeBoundary_padding (le_rfl : n ≤ n)
      (Nat.le_add_right _ _) (Nat.le_add_left _ _) hOut
  exact (finrank_complex_lowerCorner_le_hiveDirections_of_flat_of_socle
    T hL hR h hSocle hCone V hV).trans_eq hPad.symm

/-- The vertical corner is bounded by the capped hive face of the transposed
triple. This uses the actual graph lifts of dual-number tangent points. -/
theorem finrank_complex_upperCorner_le_transposed_cappedFace_of_flat_of_socle
    (hFlat : ∀ n (hn : 0 < n), Flat (isospectralToHilbert ℂ hn))
    (hSocle : punctualOrderedFiberSocleOne ℂ)
    (hCone : ∀ p q, RessayreSufficiency p q)
    (T : DiagramTriple) (hL : 0 < T.left.card) (hR : 0 < T.right.card)
    (h : T.output.card = T.left.card + T.right.card)
    (hOne : coefficient T.left T.right T.output = 1)
    (V : Submodule ℂ (DiagramTangentFamily ℂ T.diagram))
    (hV : ∀ v, v ∈ V ↔ GlobalGraphTangentLifts ℂ T.diagram hL hR ⟨rfl, rfl, h⟩ v) :
    Module.finrank ℂ (tangentFamilySector ℂ T.diagram 0 (-1) ⊓ V :
      Submodule ℂ (DiagramTangentFamily ℂ T.diagram)) ≤ fd(transposedTriple T) := by
  let hs : GraphDiagramSizes T.diagram T.left.card T.right.card := ⟨rfl, rfl, h⟩
  obtain ⟨z, hz⟩ := (hV 0).mp V.zero_mem
  let red := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)
  have hz₀ : (red ≫ z) ≫ (globalUnionGraphMap ℂ hL hR (Nat.add_pos_left hL T.right.card)).imageι =
      globalGraphMonomialPoint ℂ T.diagram hL hR hs := by
    rw [Category.assoc, hz]
    exact globalGraphTangentFamilyPoint_specialFiber ℂ T.diagram hL hR hs 0
  apply monomialGraphUpperCorner_le_of_transposedLowerCorner T hL hR h (red ≫ z) hz₀
    fd(transposedTriple T) ?_ V hV
  intro hL' hR' h' W hW
  let : Flat (isospectralToHilbert ℂ hL') := hFlat _ hL'
  let : Flat (isospectralToHilbert ℂ hR') := hFlat _ hR'
  let : Flat (isospectralToHilbert ℂ (Nat.add_pos_left hL' (transposedTriple T).right.card)) := hFlat _ _
  have hOne' : coefficient (transposedTriple T).left (transposedTriple T).right
      (transposedTriple T).output = 1 := by
    exact (coefficient_transpose T.left T.right T.output).trans hOne
  exact finrank_complex_lowerCorner_le_cappedFace_of_flat_of_socle
    (transposedTriple T) hL' hR' h' hSocle (hCone _ _) hOne' W (fun v hv ↦ (hW v).mp hv)

end QtSelection.Geometry.HamiltonianFlow
