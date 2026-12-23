import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Relations
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TensorScalarForm

/-!
# The Hilbert–Chow morphism over a rational algebra

The ordered-plane invariant algebra acts on the alternating tensor of each
chart's universal finite free quotient. Its scalar character restricts to
the universal characteristic-form coefficients, so the chart maps descend
to the symmetric product and glue.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ}

/-- The polynomial invariant values of the universal quotient on a monomial chart. -/
def chartHilbertChowHom (w : OrderedLabel.{u} n → ℕ × ℕ) :
    orderedInvariantSubalgebra S n →ₐ[S] CoordinateRing S w := by
  letI : Algebra ℚ (CoordinateRing S w) :=
    ((algebraMap S (CoordinateRing S w)).comp (algebraMap ℚ S)).toAlgebra
  let P := pointOfHom (AlgHom.id S (CoordinateRing S w))
  exact orderedTensorScalar S P.x P.y P.commute

theorem chartHilbertChowHom_comp_invariantCycleCoefficientHom (w : OrderedLabel.{u} n → ℕ × ℕ) :
    (chartHilbertChowHom S w).comp (invariantCycleCoefficientHom S n) = cycleCoefficientHom S n w := by
  let : Algebra ℚ (CoordinateRing S w) :=
    ((algebraMap S (CoordinateRing S w)).comp (algebraMap ℚ S)).toAlgebra
  let P := pointOfHom (AlgHom.id S (CoordinateRing S w))
  exact orderedTensorScalar_comp_invariantCycleCoefficientHom S P.x P.y P.commute

/-- The actual symmetric-product morphism of the positive-length Ferrers Hilbert scheme. -/
def ferrersHilbertChow (hn : 0 < n) : ferrersScheme S hn ⟶ symmetricPointSpace S n :=
  ferrersHilbertChowOfChartLifts S hn (fun D ↦ chartHilbertChowHom S (ferrersWords D))
    (fun D ↦ chartHilbertChowHom_comp_invariantCycleCoefficientHom S (ferrersWords D))

@[reassoc]
theorem ferrersChartInclusion_comp_ferrersHilbertChow (hn : 0 < n) (D : FerrersIndex.{u} n) :
    ferrersChartInclusion S hn D ≫ ferrersHilbertChow S hn =
      chartSymmetricMap S D (chartHilbertChowHom S (ferrersWords D)) :=
  ferrersChartInclusion_comp_ferrersHilbertChowOfChartLifts S hn _ _ D

@[reassoc]
theorem ferrersHilbertChow_comp_symmetricCycleMap (hn : 0 < n) :
    ferrersHilbertChow S hn ≫ symmetricCycleMap S n = ferrersCycleMap S hn :=
  ferrersHilbertChowOfChartLifts_comp_symmetricCycleMap S hn _ _

/-- The symmetric product is a scheme over the coefficient ring. -/
def symmetricPointToBase (n : ℕ) : symmetricPointSpace S n ⟶ Spec (CommRingCat.of S) :=
  Spec.map (CommRingCat.ofHom (algebraMap S (orderedInvariantSubalgebra S n)))

omit [Algebra ℚ S] in
@[reassoc]
theorem symmetricCycleMap_comp_toBase :
    symmetricCycleMap S n ≫ cycleCoefficientToBase S n = symmetricPointToBase S n :=
  spec_algHom_comp_algebraMap (invariantCycleCoefficientHom S n)

@[reassoc]
theorem ferrersHilbertChow_comp_toBase (hn : 0 < n) :
    ferrersHilbertChow S hn ≫ symmetricPointToBase S n = ferrersToBase S hn := by
  rw [← symmetricCycleMap_comp_toBase, ← Category.assoc,
    ferrersHilbertChow_comp_symmetricCycleMap, ferrersCycleMap_comp_toBase]

/-- A chart point maps to an ordered cycle with labels forgotten exactly when their forms agree. -/
theorem chartPoint_hilbertChow_eq_orderedPoint_iff {R : Type u} [CommRing R] [Algebra S R]
    (hn : 0 < n) (D : FerrersIndex.{u} n)
    (f : CoordinateRing S (ferrersWords D) →ₐ[S] R) (p : OrderedLabel.{u} n → R × R) :
    (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ferrersChartInclusion S hn D) ≫
        ferrersHilbertChow S hn = orderedPointOf S p ≫ orderedToSymmetricPointSpace S n ↔
      (pointOfHom f).cycleForm = orderedPointForm p := by
  have : IsClosedImmersion (symmetricCycleMap S n) := symmetricCycleMap_isClosedImmersion S n
  rw [← cancel_mono (symmetricCycleMap S n)]
  simpa only [Category.assoc, ferrersHilbertChow_comp_symmetricCycleMap,
    orderedToSymmetricPointSpace_comp_symmetricCycleMap] using
    chartOrderedPoint_compatible_iff S hn D f p

/-- The ordered coefficient fibre product is the pullback along Hilbert–Chow. -/
def orderedCoefficientFiberProduct_iso_hilbertChowPullback (hn : 0 < n) :
    orderedCoefficientFiberProduct S hn ≅
      pullback (ferrersHilbertChow S hn) (orderedToSymmetricPointSpace S n) :=
  orderedCoefficientFiberProduct_iso_pullback S hn _ (ferrersHilbertChow_comp_symmetricCycleMap S hn)

end QtSelection.Geometry.MonomialChart.Atlas
