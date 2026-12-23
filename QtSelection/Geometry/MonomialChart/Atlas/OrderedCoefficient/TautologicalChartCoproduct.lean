import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalProduct
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalQuotient
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ReducedChart

/-!
# The coproduct of the tautological chart algebras

The labelled chart presentation represents one map from the tautological
family at each label.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Representable QuadraticChart

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "ChartRing" => CoordinateRing S (ferrersWords D)
local notation "TautologicalRing" => Plane (R := ChartRing) ⧸ orderedChartTautologicalIdeal S D

/-- Map the tautological chart algebra into the factor for a given label. -/
abbrev orderedChartLabelledInclusion (i : OrderedLabel.{u} n) :
    TautologicalRing →ₐ[ChartRing] orderedChartLabelledRing S D :=
  labelledPlaneInclusion (orderedChartTautologicalIdeal S D) i

@[simp]
theorem orderedChartLabelledInclusion_mk (i : OrderedLabel.{u} n) (q : Plane (R := ChartRing)) :
    orderedChartLabelledInclusion S D i (Ideal.Quotient.mk _ q) =
      Ideal.Quotient.mk (orderedChartLabelledIdeal S D) (orderedChartLabelRename S D i q) :=
  labelledPlaneInclusion_mk (orderedChartTautologicalIdeal S D) i q

/-- The tautological family over the Ferrers chart. -/
abbrev orderedChartTautologicalOver : Over (Spec (CommRingCat.of ChartRing)) :=
  planeQuotientOver (orderedChartTautologicalIdeal S D)

/-- The scheme of labelled tautological points over the Ferrers chart. -/
abbrev orderedChartLabelledOver : Over (Spec (CommRingCat.of ChartRing)) :=
  labelledPlaneOver (orderedChartTautologicalIdeal S D) (OrderedLabel.{u} n)

/-- The projections to the labelled copies of the tautological family. -/
abbrev orderedChartLabelledFan : Fan (fun _ : OrderedLabel.{u} n ↦ orderedChartTautologicalOver S D) :=
  labelledPlaneFan (orderedChartTautologicalIdeal S D) (OrderedLabel.{u} n)

/-- The labelled chart is the product of the tautological families over the chart. -/
def orderedChartLabelledFanIsLimit : IsLimit (orderedChartLabelledFan S D) :=
  labelledPlaneFanIsLimit (orderedChartTautologicalIdeal S D) (OrderedLabel.{u} n)

variable {B : Type*} [CommRing B] [Algebra (CoordinateRing S (ferrersWords D)) B]

/-- Extend one chart-algebra homomorphism for each labelled tautological family. -/
abbrev orderedChartLabelledLift (f : OrderedLabel.{u} n → (TautologicalRing →ₐ[ChartRing] B)) :
    orderedChartLabelledRing S D →ₐ[ChartRing] B :=
  labelledPlaneLift (orderedChartTautologicalIdeal S D) f

@[simp]
theorem orderedChartLabelledLift_comp
    (f : OrderedLabel.{u} n → (TautologicalRing →ₐ[ChartRing] B)) (i : OrderedLabel.{u} n) :
    (orderedChartLabelledLift S D f).comp (orderedChartLabelledInclusion S D i) = f i :=
  labelledPlaneLift_comp (orderedChartTautologicalIdeal S D) f i

/-- A homomorphism of the labelled chart algebra is determined by its labelled factors. -/
theorem orderedChartLabelledHom_ext {f g : orderedChartLabelledRing S D →ₐ[ChartRing] B}
    (h : ∀ i, f.comp (orderedChartLabelledInclusion S D i) =
      g.comp (orderedChartLabelledInclusion S D i)) : f = g :=
  labelledPlaneHom_ext (orderedChartTautologicalIdeal S D) h

/-- The quotient to the reduced ordered chart is a homomorphism over the Hilbert chart. -/
def orderedChartTautologicalQuotientAlgHom (hn : 0 < n) :
    orderedChartLabelledRing S D →ₐ[ChartRing] reducedOrderedChartRing S D where
  __ := orderedChartTautologicalQuotient S D hn
  commutes' a := by
    change orderedChartTautologicalQuotient S D hn (Ideal.Quotient.mk _ (MvPolynomial.C a)) =
      Ideal.Quotient.mk _ (orderedChartInputHom S D a)
    rw [orderedChartTautologicalQuotient_mk, orderedChartPolynomialEval, MvPolynomial.eval₂Hom_C]

/-- The reduced ordered chart as a scheme over its Hilbert chart. -/
abbrev reducedOrderedChartOver : Over (Spec (CommRingCat.of ChartRing)) :=
  Over.mk (reducedOrderedChartToChart S D)

/-- The isospectral chart maps over the Hilbert chart into the product of labelled families. -/
def isospectralChartToLabelledFamilies (hn : 0 < n) :
    reducedOrderedChartOver S D ⟶ orderedChartLabelledOver S D :=
  Over.homMk (Spec.map (CommRingCat.ofHom (orderedChartTautologicalQuotient S D hn))) (by
    change Spec.map (CommRingCat.ofHom (orderedChartTautologicalQuotient S D hn)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ChartRing (orderedChartLabelledRing S D))) =
        reducedOrderedChartToChart S D
    rw [reducedOrderedChartToChart_eq, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext (orderedChartTautologicalQuotientAlgHom S D hn).commutes)

instance isospectralChartToLabelledFamilies_isClosedImmersion (hn : 0 < n) :
    IsClosedImmersion (isospectralChartToLabelledFamilies S D hn).left :=
  IsClosedImmersion.spec_of_surjective _ (orderedChartTautologicalQuotient_surjective S D hn)

end QtSelection.Geometry.MonomialChart.Atlas
