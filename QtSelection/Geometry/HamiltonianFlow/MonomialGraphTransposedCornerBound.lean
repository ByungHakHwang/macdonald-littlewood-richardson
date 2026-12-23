import QtSelection.Geometry.HamiltonianFlow.MonomialGraphTangentSpace
import QtSelection.Geometry.HamiltonianFlow.UnionGraphOrientedInduction
import QtSelection.Geometry.RowPolynomial.TransposeGraphTangent

/-!
# Bounding the upper graph corner by the lower corner after axis exchange
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.HamiltonianFlow

open MonomialChart.Atlas Replication


local notation "Tangent(" T ")" => DiagramTangentFamily ℂ (DiagramTriple.diagram T)
local notation "lower(" T "," V ")" =>
  Module.finrank ℂ (tangentFamilySector ℂ (DiagramTriple.diagram T) (-1) 0 ⊓ V :
    Submodule ℂ (Tangent(T)))

private theorem apply_lowerCorner_bound_of_sized_diagrams
    (T : DiagramTriple) (D : Role → YoungDiagram) (hd : D = T.diagram)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes D n m) (c : ℕ)
    (hLower : ∀ (hL : 0 < T.left.card) (hR : 0 < T.right.card)
      (hs : T.output.card = T.left.card + T.right.card) (V : Submodule ℂ (Tangent(T))),
      (∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts ℂ T.diagram hL hR ⟨rfl, rfl, hs⟩ φ) →
        lower(T, V) ≤ c)
    (V : Submodule ℂ (DiagramTangentFamily ℂ D))
    (hV : ∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts ℂ D hn hm h φ) :
    Module.finrank ℂ (tangentFamilySector ℂ D (-1) 0 ⊓ V :
      Submodule ℂ (DiagramTangentFamily ℂ D)) ≤ c := by
  subst D
  have h₁ : T.left.card = n := h.1
  have h₂ : T.right.card = m := h.2.1
  subst n
  subst m
  exact hLower hn hm h.2.2 V hV

/-- A bound on the actual lower corner of the conjugate triple also bounds
the upper corner of the original monomial graph point. -/
theorem monomialGraphUpperCorner_le_of_transposedLowerCorner
    (T : DiagramTriple) (hL : 0 < T.left.card) (hR : 0 < T.right.card)
    (hs : T.output.card = T.left.card + T.right.card)
    (z : Spec (CommRingCat.of ℂ) ⟶ globalUnionGraphClosure ℂ hL hR (Nat.add_pos_left hL T.right.card))
    (hz : z ≫ (globalUnionGraphMap ℂ hL hR (Nat.add_pos_left hL T.right.card)).imageι =
      globalGraphMonomialPoint ℂ T.diagram hL hR ⟨rfl, rfl, hs⟩)
    (c : ℕ)
    (hLower : ∀ (hL' : 0 < (transposedTriple T).left.card)
      (hR' : 0 < (transposedTriple T).right.card)
      (hs' : (transposedTriple T).output.card =
        (transposedTriple T).left.card + (transposedTriple T).right.card)
      (W : Submodule ℂ (Tangent(transposedTriple T))),
      (∀ φ, φ ∈ W ↔
        GlobalGraphTangentLifts ℂ (transposedTriple T).diagram hL' hR' ⟨rfl, rfl, hs'⟩ φ) →
        lower(transposedTriple T, W) ≤ c)
    (V : Submodule ℂ (Tangent(T)))
    (hV : ∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts ℂ T.diagram hL hR ⟨rfl, rfl, hs⟩ φ) :
    Module.finrank ℂ (tangentFamilySector ℂ T.diagram 0 (-1) ⊓ V : Submodule ℂ (Tangent(T))) ≤ c := by
  let h : GraphDiagramSizes T.diagram T.left.card T.right.card := ⟨rfl, rfl, hs⟩
  let D : Role → YoungDiagram := fun i ↦ (T.diagram i).transpose
  let z' := z ≫ coordinateChangeUnionClosure hL hR (planeAxisExchange ℂ)
  have hz' := globalGraphMonomialPoint_axisExchange_factor ℂ T.diagram hL hR h z hz
  obtain ⟨W, hW⟩ :=
    exists_monomialGraphTangentSubmodule ℂ D hL hR (h.transpose T.diagram) z' hz'
  let e := transposeGraphTangentSectorEquiv ℂ T.diagram hL hR h 0 (-1) V W hV hW
  exact e.finrank_eq.le.trans
    (apply_lowerCorner_bound_of_sized_diagrams (transposedTriple T) D (diagram_transposedTriple T) hL hR
      (h.transpose T.diagram) c hLower W hW)

end QtSelection.Geometry.HamiltonianFlow
