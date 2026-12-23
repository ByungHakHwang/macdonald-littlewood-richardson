import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ReducedChart

/-!
# Evaluating the ordered chart on a ring
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)
variable {T : Type u} [CommRing T]

local notation "ChartRing" => CoordinateRing S (ferrersWords D)
local notation "chartCycle" => chartCycleMap S n (ferrersWords D)
local notation "ordCycle" => orderedCycleMap S n
variable (f : CoordinateRing S (ferrersWords D) →+* T) (g : OrderedCoordinateRing S n →+* T)
variable (h : f.comp (cycleCoefficientHom S n (ferrersWords D)).toRingHom =
  g.comp (orderedCycleCoefficientHom S n).toRingHom)

include h in
private theorem chartRingLift_compatible :
    Spec.map (CommRingCat.ofHom f) ≫ chartCycle = Spec.map (CommRingCat.ofHom g) ≫ ordCycle := by
  unfold chartCycleMap orderedCycleMap
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, h]

private def chartRingLiftSpec : Spec (CommRingCat.of T) ⟶
    Spec (CommRingCat.of (orderedChartRing S D)) :=
  pullback.lift (Spec.map (CommRingCat.ofHom f)) (Spec.map (CommRingCat.ofHom g))
    (chartRingLift_compatible S D f g h) ≫ (orderedChartFiberProductIso S D).hom

/-- Compatible chart and label evaluations give an evaluation of the ordered chart ring. -/
def orderedChartRingLift : orderedChartRing S D →+* T :=
  (Spec.preimage (chartRingLiftSpec S D f g h)).hom

@[simp]
theorem orderedChartRingLift_comp_input :
    (orderedChartRingLift S D f g h).comp (orderedChartInputHom S D) = f := by
  have hProj : chartRingLiftSpec S D f g h ≫
      Spec.map (CommRingCat.ofHom (orderedChartInputHom S D)) = Spec.map (CommRingCat.ofHom f) := by
    rw [← orderedChartFiberProductIso_inv_fst, chartRingLiftSpec, Category.assoc,
      Iso.hom_inv_id_assoc, pullback.lift_fst]
  have he := congrArg (fun a ↦ (Spec.preimage a).hom) hProj
  simpa only [Spec.preimage_comp, Spec.preimage_map, CommRingCat.hom_comp,
    CommRingCat.hom_ofHom, orderedChartRingLift] using he

@[simp]
theorem orderedChartRingLift_comp_points :
    (orderedChartRingLift S D f g h).comp (orderedChartPointHom S D) = g := by
  have hProj : chartRingLiftSpec S D f g h ≫
      Spec.map (CommRingCat.ofHom (orderedChartPointHom S D)) = Spec.map (CommRingCat.ofHom g) := by
    rw [← orderedChartFiberProductIso_inv_snd, chartRingLiftSpec, Category.assoc,
      Iso.hom_inv_id_assoc, pullback.lift_snd]
  have he := congrArg (fun a ↦ (Spec.preimage a).hom) hProj
  simpa only [Spec.preimage_comp, Spec.preimage_map, CommRingCat.hom_comp,
    CommRingCat.hom_ofHom, orderedChartRingLift] using he

/-- With reduced values, an ordered chart evaluation factors through the reduced chart. -/
def reducedOrderedChartRingLift [IsReduced T] : reducedOrderedChartRing S D →+* T :=
  Ideal.Quotient.lift _ (orderedChartRingLift S D f g h) (by
    rintro r ⟨k, hk⟩
    apply IsNilpotent.eq_zero
    exact ⟨k, by rw [← map_pow, hk, map_zero]⟩)

@[simp]
theorem reducedOrderedChartRingLift_mk [IsReduced T] (r : orderedChartRing S D) :
    reducedOrderedChartRingLift S D f g h (Ideal.Quotient.mk _ r) =
      orderedChartRingLift S D f g h r := rfl

end QtSelection.Geometry.MonomialChart.Atlas
