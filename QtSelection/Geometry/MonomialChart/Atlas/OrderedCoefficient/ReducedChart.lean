import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartRing
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral

/-!
# Ferrers charts of the isospectral Hilbert scheme
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

variable (S : Type u) [CommRing S] {n : ℕ} (hn : 0 < n) (D : FerrersIndex.{u} n)

local notation "RawChart" => Spec (CommRingCat.of (orderedChartRing S D))
local notation "chartCycle" => chartCycleMap S n (ferrersWords D)
local notation "ordCycle" => orderedCycleMap S n
local notation "hilbCycle" => ferrersCycleMap S hn
local notation "incl" => ferrersChartInclusion S hn D
local notation "rawToChart" => Spec.map (CommRingCat.ofHom (orderedChartInputHom S D))
local notation "rawToPoints" => Spec.map (CommRingCat.ofHom (orderedChartPointHom S D))

private theorem orderedChart_isPullback :
    IsPullback rawToPoints rawToChart ordCycle (incl ≫ hilbCycle) := by
  rw [ferrersChartInclusion_comp_ferrersCycleMap]
  exact ((IsPullback.of_hasPullback chartCycle ordCycle).flip).of_iso'
    (orderedChartFiberProductIso S D).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

/-- Include the affine tensor-product chart in the ordered coefficient fibre product. -/
def orderedChartToFiberProduct : RawChart ⟶ orderedCoefficientFiberProduct S hn :=
  ((IsPullback.of_hasPullback hilbCycle ordCycle).flip).lift rawToPoints
    (rawToChart ≫ incl) (by rw [(orderedChart_isPullback S hn D).w, Category.assoc])

/-- The tensor-product chart is the inverse image of its Ferrers chart. -/
theorem orderedChartToFiberProduct_isPullback :
    IsPullback (orderedChartToFiberProduct S hn D) rawToChart (pullback.fst hilbCycle ordCycle)
      incl :=
  (orderedChart_isPullback S hn D).of_right' ((IsPullback.of_hasPullback hilbCycle ordCycle).flip)

instance : IsOpenImmersion (orderedChartToFiberProduct S hn D) := by
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (orderedChartToFiberProduct_isPullback S hn D).flip (inferInstance : IsOpenImmersion incl)

/-- The reduced tensor-product coordinate ring on an ordered Ferrers chart. -/
abbrev reducedOrderedChartRing := orderedChartRing S D ⧸ nilradical (orderedChartRing S D)

/-- The reduced ordered chart ring is an algebra over the Hilbert chart ring. -/
instance reducedOrderedChartAlgebra :
    Algebra (CoordinateRing S (ferrersWords D)) (reducedOrderedChartRing S D) :=
  ((Ideal.Quotient.mk _).comp (orderedChartInputHom S D)).toAlgebra

local notation "ReducedChart" => Spec (CommRingCat.of (reducedOrderedChartRing S D))
local notation "quotientMap" =>
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nilradical (orderedChartRing S D))))

/-- The map from the reduced ordered chart to the Hilbert chart. -/
abbrev reducedOrderedChartToChart : ReducedChart ⟶ chart S (ferrersWords D) :=
  quotientMap ≫ rawToChart

theorem reducedOrderedChartToChart_eq :
    reducedOrderedChartToChart S D = Spec.map (CommRingCat.ofHom
      (algebraMap (CoordinateRing S (ferrersWords D)) (reducedOrderedChartRing S D))) := by
  change quotientMap ≫ rawToChart = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

/-- The reduced ordered chart includes in the reduction of the global coefficient scheme. -/
def reducedOrderedChartInclusion : ReducedChart ⟶ reducedOrderedFiberProduct S hn :=
  (schemeReductionSpecIso (CommRingCat.of (orderedChartRing S D))).hom ≫
    schemeReductionMap (orderedChartToFiberProduct S hn D)

theorem reducedOrderedChartInclusion_isPullback :
    IsPullback (reducedOrderedChartInclusion S hn D) (reducedOrderedChartToChart S D)
      (reducedOrderedToHilbert S hn) incl := by
  have h := IsPullback.paste_vert
    (schemeReduction_isPullback_of_isOpenImmersion (orderedChartToFiberProduct S hn D))
    (orderedChartToFiberProduct_isPullback S hn D)
  exact h.of_iso' (schemeReductionSpecIso (CommRingCat.of (orderedChartRing S D)))
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [reducedOrderedChartInclusion])
    (by simp [reducedOrderedChartToChart]) (by simp) (by simp)

/-- The reduced ordered chart is finite over the Hilbert chart. -/
theorem reducedOrderedChartRing_finite (hpos : 0 < n) :
    Module.Finite (CoordinateRing S (ferrersWords D)) (reducedOrderedChartRing S D) := by
  have h : IsFinite (reducedOrderedChartToChart S D) :=
    MorphismProperty.of_isPullback (P := @IsFinite)
      (reducedOrderedChartInclusion_isPullback S hpos D) inferInstance
  rw [reducedOrderedChartToChart_eq, IsFinite.SpecMap_iff] at h
  exact RingHom.finite_algebraMap.mp h

variable [Algebra ℚ S]

/-- The affine reduced chart in the isospectral Hilbert scheme. -/
def isospectralChartInclusion : ReducedChart ⟶ isospectralHilbertScheme S hn :=
  reducedOrderedChartInclusion S hn D ≫ (isospectralHilbertSchemeIso S hn).hom

/-- The isospectral inverse image of a Ferrers chart has the reduced tensor-product ring. -/
theorem isospectralChartInclusion_isPullback :
    IsPullback (isospectralChartInclusion S hn D) (reducedOrderedChartToChart S D)
      (isospectralToHilbert S hn) incl :=
  (reducedOrderedChartInclusion_isPullback S hn D).of_iso (Iso.refl _)
    (isospectralHilbertSchemeIso S hn) (Iso.refl _) (Iso.refl _)
    (by simp [isospectralChartInclusion]) (by simp) (by simp) (by simp)

instance : IsOpenImmersion (isospectralChartInclusion S hn D) := by
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isospectralChartInclusion_isPullback S hn D).flip (inferInstance : IsOpenImmersion incl)

end QtSelection.Geometry.MonomialChart.Atlas
