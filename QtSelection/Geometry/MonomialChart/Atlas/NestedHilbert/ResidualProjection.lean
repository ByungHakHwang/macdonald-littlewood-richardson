import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.Proper
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualPoint

/-!
# The nested Hilbert projection retaining the residual point

The containing length and the scalar action on the residual line together
specify a morphism to the product of the bigger Hilbert scheme and the plane.
It is proper because forgetting the point is proper and the plane is separated.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)
open Representable

universe u

variable (S : Type u) [CommRing S]

local notation "Plane" => Spec (CommRingCat.of (MvPolynomial PlaneVar S))
local notation "planeBase" => Spec.algebraMap S (MvPolynomial PlaneVar S)

@[reassoc]
theorem ferrersSchemeLengthOneIsoPlane_overBase :
    (ferrersSchemeLengthOneIsoPlane S).hom ≫ planeBase = hilbertToBase S 1 := by
  let j := ferrersChartInclusion S Nat.one_pos lengthOneFerrersIndex
  let e := ferrersChartRingLengthOneEquiv S lengthOneFerrersIndex
  have hj : j ≫ hilbertToBase S 1 = chartToBase S (ferrersWords lengthOneFerrersIndex) :=
    chartInGlued_comp_gluedToBase S ferrersWords (ferrersWords_hasOne Nat.one_pos) lengthOneFerrersIndex
  apply (cancel_epi j).mp
  rw [hj]
  change (asIso j).hom ≫ ((asIso j).inv ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom)) ≫ planeBase = _
  rw [Category.assoc (asIso j).inv, Iso.hom_inv_id_assoc]
  change Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ Spec.algebraMap S (MvPolynomial PlaneVar S) = _
  exact spec_algHom_comp_algebraMap e.symm.toAlgHom

variable (n : ℕ)

@[reassoc]
theorem nestedHilbertResidualToPlane_overBase :
    nestedHilbertResidualToPlane S n ≫ planeBase =
      nestedHilbertSecondProjection S n (n + 1) ≫ hilbertToBase S (n + 1) := by
  rw [nestedHilbertResidualToPlane, Category.assoc, ferrersSchemeLengthOneIsoPlane_overBase,
    nestedHilbertResidualToHilbert_over_base, nestedHilbertSecondProjection, Category.assoc, ← pullback.condition]

/-- The ambient containing-family and residual-point scheme. -/
abbrev nestedHilbertPlaneResidualAmbient := pullback (hilbertToBase S (n + 1)) planeBase

/-- The projection retaining the containing ideal and the residual point. -/
def nestedHilbertToPlaneResidualAmbient : nestedHilbertScheme S n (n + 1) ⟶ nestedHilbertPlaneResidualAmbient S n :=
  pullback.lift (nestedHilbertSecondProjection S n (n + 1))
    (nestedHilbertResidualToPlane S n) (nestedHilbertResidualToPlane_overBase S n).symm

@[reassoc (attr := simp)]
theorem nestedHilbertToPlaneResidualAmbient_fst :
    nestedHilbertToPlaneResidualAmbient S n ≫ pullback.fst _ _ = nestedHilbertSecondProjection S n (n + 1) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem nestedHilbertToPlaneResidualAmbient_snd :
    nestedHilbertToPlaneResidualAmbient S n ≫ pullback.snd _ _ = nestedHilbertResidualToPlane S n :=
  pullback.lift_snd _ _ _

instance : IsProper (nestedHilbertToPlaneResidualAmbient S n) := by
  let π := pullback.fst (hilbertToBase S (n + 1)) planeBase
  let : IsProper (nestedHilbertToPlaneResidualAmbient S n ≫ π) := by
    rw [nestedHilbertToPlaneResidualAmbient_fst]
    infer_instance
  exact IsProper.of_comp _ π

end QtSelection.Geometry.MonomialChart.Atlas
