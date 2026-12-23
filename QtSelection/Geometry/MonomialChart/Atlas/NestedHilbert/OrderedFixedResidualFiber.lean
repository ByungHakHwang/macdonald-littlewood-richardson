import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedResidualProjection
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedResidualLinear

/-!
# The fixed residual fibre of the ordered nested projection

The plane and length-one Hilbert presentations of the distinguished point
are identified. The ordered residual fibre has the same topological Krull
dimension as the ordinary fixed residual fibre, and agrees as a scheme
whenever the latter is reduced.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u

variable (S : Type u) [CommRing S] (n : ℕ)

local notation "ePlane" => ferrersSchemeLengthOneIsoPlane S
local notation "planeBase" => Spec.algebraMap S (MvPolynomial PlaneVar S)

/-- Replace the length-one Hilbert factor by the actual affine plane. -/
def nestedHilbertResidualAmbientIsoPlane :
    nestedHilbertResidualAmbient S n ≅ nestedHilbertPlaneResidualAmbient S n :=
  asIso (pullback.map (hilbertToBase S (n + 1)) (hilbertToBase S 1)
    (hilbertToBase S (n + 1)) planeBase (𝟙 _) (ePlane).hom (𝟙 _)
    (by simp) (by rw [Category.comp_id, ferrersSchemeLengthOneIsoPlane_overBase]))

@[reassoc (attr := simp)]
theorem nestedHilbertResidualAmbientIsoPlane_hom_fst :
    (nestedHilbertResidualAmbientIsoPlane S n).hom ≫ pullback.fst _ _ = pullback.fst _ _ := by
  simp [nestedHilbertResidualAmbientIsoPlane]

@[reassoc (attr := simp)]
theorem nestedHilbertResidualAmbientIsoPlane_hom_snd :
    (nestedHilbertResidualAmbientIsoPlane S n).hom ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ (ePlane).hom := by
  simp [nestedHilbertResidualAmbientIsoPlane]

@[reassoc]
theorem nestedHilbertLargerResidualMap_comp_residualAmbientIsoPlane :
    nestedHilbertLargerResidualMap S n ≫ (nestedHilbertResidualAmbientIsoPlane S n).hom =
      nestedHilbertToPlaneResidualAmbient S n := by
  apply pullback.hom_ext
  · rw [Category.assoc, nestedHilbertResidualAmbientIsoPlane_hom_fst, nestedHilbertToPlaneResidualAmbient_fst]
    exact pullback.lift_fst _ _ _
  · rw [Category.assoc, nestedHilbertResidualAmbientIsoPlane_hom_snd, nestedHilbertToPlaneResidualAmbient_snd,
      ← Category.assoc, nestedHilbertLargerResidualMap, pullback.lift_snd]
    rfl

variable [Algebra ℚ S]


variable (G : AffineFamily PlaneVar S (n + 1)) (c : PlaneVar → S)

end QtSelection.Geometry.MonomialChart.Atlas
