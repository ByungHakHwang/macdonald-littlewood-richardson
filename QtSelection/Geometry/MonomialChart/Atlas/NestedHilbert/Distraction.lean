import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AffinePair
import QtSelection.Geometry.MonomialChart.Distraction.OrderedFamily
import QtSelection.Geometry.MonomialChart.PlaneParameterOpen

/-!
# Simultaneous Newton smoothing of a nested monomial pair
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Distraction

/-- Both Newton families use the same coordinate grid, so their equations
reverse inclusion of the diagrams. -/
theorem newtonIdeal_antitone {R : Type*} [CommRing R] (u : R) (a b : ℕ → R) :
    Antitone (fun D ↦ newtonIdeal D u a b) := by
  intro D E h
  apply Ideal.span_mono
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨c, fun hc' ↦ hc (h hc'), rfl⟩

end QtSelection.Geometry.MonomialChart.Distraction

open AlgebraicGeometry CategoryTheory
namespace QtSelection.Geometry.MonomialChart.Atlas

open Distraction Replication
open QuadraticChart (PlaneVar)

universe u
variable (K : Type u) [Field K] [CharZero K] (D E : YoungDiagram)

theorem namedStandardSmoothingFamily_containment (h : D ≤ E) :
    (namedStandardSmoothingFamily K E).ideal ≤ (namedStandardSmoothingFamily K D).ideal := by
  change (newtonIdeal E Polynomial.X _ _).map (RowPolynomials.namedPlaneEquiv (Polynomial K)).toRingHom ≤
    (newtonIdeal D Polynomial.X _ _).map (RowPolynomials.namedPlaneEquiv (Polynomial K)).toRingHom
  exact Ideal.map_mono (newtonIdeal_antitone _ _ _ h)

theorem namedDiagramAffineFamily_containment (h : D ≤ E) :
    (namedDiagramAffineFamily K E).ideal ≤ (namedDiagramAffineFamily K D).ideal := by
  rw [← namedStandardSmoothingFamily_zero K D, ← namedStandardSmoothingFamily_zero K E]
  exact Ideal.map_mono (namedStandardSmoothingFamily_containment K D E h)

/-- A single polynomial curve smooths both monomial families and preserves
their containment over the entire parameter line. -/
def namedStandardNestedSmoothing (h : D ≤ E) :
    Spec (CommRingCat.of (Polynomial K)) ⟶ nestedHilbertScheme K D.card E.card :=
  nestedHilbertClassifying (S := K) (namedStandardSmoothingFamily K D) (namedStandardSmoothingFamily K E)
    (namedStandardSmoothingFamily_containment K D E h)

set_option backward.isDefEq.respectTransparency false in
theorem namedStandardNestedSmoothing_zero (h : D ≤ E) :
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) ≫ namedStandardNestedSmoothing K D E h =
      nestedHilbertClassifying (S := K) (namedDiagramAffineFamily K D) (namedDiagramAffineFamily K E)
        (namedDiagramAffineFamily_containment K D E h) := by
  change Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : K)).toRingHom) ≫
    namedStandardNestedSmoothing K D E h = _
  rw [namedStandardNestedSmoothing,
    nestedHilbertClassifying_baseChange (S := K) _ _ _ (Polynomial.aeval (0 : K))]
  apply nestedHilbert_affinePoint_ext
  · rw [nestedHilbertClassifying_overBase, nestedHilbertClassifying_overBase]
  · simpa only [nestedHilbertClassifying_firstFamily] using (show (namedStandardSmoothingFamily K D).baseChange
      (Polynomial.aeval (0 : K)).toRingHom = _ from namedStandardSmoothingFamily_zero K D)
  · simpa only [nestedHilbertClassifying_secondFamily] using (show (namedStandardSmoothingFamily K E).baseChange
      (Polynomial.aeval (0 : K)).toRingHom = _ from namedStandardSmoothingFamily_zero K E)

end QtSelection.Geometry.MonomialChart.Atlas
