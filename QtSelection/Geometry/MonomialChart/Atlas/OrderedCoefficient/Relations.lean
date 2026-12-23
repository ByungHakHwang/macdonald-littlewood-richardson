import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Generation

/-!
# Relations and descent to the symmetric product

The kernel of the ordered coefficient map gives the equations of the
symmetric product in the coefficient space. A coefficient map factors
through the invariant algebra when it kills these relations. For the
Ferrers atlas the chart factors agree on overlaps by monomorphism of the
closed immersion of the symmetric product.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

variable (S : Type u) [CommRing S]

section Charts

variable {n : ℕ}

/-- An invariant-algebra map makes the associated Ferrers chart a scheme over the symmetric
product. -/
def chartSymmetricMap (D : FerrersIndex.{u} n)
    (g : orderedInvariantSubalgebra S n →ₐ[S] CoordinateRing S (ferrersWords D)) :
    chart S (ferrersWords D) ⟶ symmetricPointSpace S n :=
  Spec.map (CommRingCat.ofHom g.toRingHom)

@[reassoc]
theorem chartSymmetricMap_comp_symmetricCycleMap (D : FerrersIndex.{u} n)
    (g : orderedInvariantSubalgebra S n →ₐ[S] CoordinateRing S (ferrersWords D))
    (hg : g.comp (invariantCycleCoefficientHom S n) = cycleCoefficientHom S n (ferrersWords D)) :
    chartSymmetricMap S D g ≫ symmetricCycleMap S n = chartCycleMap S n (ferrersWords D) := by
  unfold chartSymmetricMap symmetricCycleMap chartCycleMap
  rw [spec_algHom_comp, hg]

variable [Algebra ℚ S]

/-- Chartwise invariant-algebra lifts give a single morphism to the symmetric product. -/
def ferrersHilbertChowOfChartLifts (hn : 0 < n)
    (g : ∀ D : FerrersIndex.{u} n,
      orderedInvariantSubalgebra S n →ₐ[S] CoordinateRing S (ferrersWords D))
    (hg : ∀ D, (g D).comp (invariantCycleCoefficientHom S n) =
      cycleCoefficientHom S n (ferrersWords D)) :
    ferrersScheme S hn ⟶ symmetricPointSpace S n := by
  let _ : IsClosedImmersion (symmetricCycleMap S n) := symmetricCycleMap_isClosedImmersion S n
  refine Multicoequalizer.desc (glueData S ferrersWords (ferrersWords_hasOne hn)).toGlueData.diagram _
    (fun D ↦ chartSymmetricMap S D (g D)) (fun p ↦ ?_)
  change FerrersIndex.{u} n × FerrersIndex.{u} n at p
  change inclusion S (ferrersWords p.1) (ferrersWords p.2) ≫ chartSymmetricMap S p.1 (g p.1) =
    (transition S (ferrersWords p.1) (ferrersWords p.2) ≫
      inclusion S (ferrersWords p.2) (ferrersWords p.1)) ≫ chartSymmetricMap S p.2 (g p.2)
  apply (cancel_mono (symmetricCycleMap S n)).mp
  simpa only [Category.assoc, chartSymmetricMap_comp_symmetricCycleMap S p.1 (g p.1) (hg p.1),
    chartSymmetricMap_comp_symmetricCycleMap S p.2 (g p.2) (hg p.2)] using
    chartCycleMap_overlap S n (ferrersWords p.1) (ferrersWords p.2)

@[reassoc]
theorem ferrersChartInclusion_comp_ferrersHilbertChowOfChartLifts (hn : 0 < n)
    (g : ∀ D : FerrersIndex.{u} n,
      orderedInvariantSubalgebra S n →ₐ[S] CoordinateRing S (ferrersWords D))
    (hg : ∀ D, (g D).comp (invariantCycleCoefficientHom S n) =
      cycleCoefficientHom S n (ferrersWords D)) (D : FerrersIndex.{u} n) :
    ferrersChartInclusion S hn D ≫ ferrersHilbertChowOfChartLifts S hn g hg =
      chartSymmetricMap S D (g D) :=
  Multicoequalizer.π_desc _ _ _ _ _

@[reassoc]
theorem ferrersHilbertChowOfChartLifts_comp_symmetricCycleMap (hn : 0 < n)
    (g : ∀ D : FerrersIndex.{u} n,
      orderedInvariantSubalgebra S n →ₐ[S] CoordinateRing S (ferrersWords D))
    (hg : ∀ D, (g D).comp (invariantCycleCoefficientHom S n) =
      cycleCoefficientHom S n (ferrersWords D)) :
    ferrersHilbertChowOfChartLifts S hn g hg ≫ symmetricCycleMap S n = ferrersCycleMap S hn := by
  apply Multicoequalizer.hom_ext
  intro D
  change FerrersIndex.{u} n at D
  change ferrersChartInclusion S hn D ≫ ferrersHilbertChowOfChartLifts S hn g hg ≫
    symmetricCycleMap S n = ferrersChartInclusion S hn D ≫ ferrersCycleMap S hn
  rw [ferrersChartInclusion_comp_ferrersHilbertChowOfChartLifts_assoc,
    ferrersChartInclusion_comp_ferrersCycleMap, chartSymmetricMap_comp_symmetricCycleMap S D _ (hg D)]

/-- Once the Ferrers coefficient map factors through the symmetric product, its ordered
coefficient fibre product is the corresponding pullback over the symmetric product. -/
def orderedCoefficientFiberProduct_iso_pullback (hn : 0 < n)
    (f : ferrersScheme S hn ⟶ symmetricPointSpace S n)
    (hf : f ≫ symmetricCycleMap S n = ferrersCycleMap S hn) :
    orderedCoefficientFiberProduct S hn ≅ pullback f (orderedToSymmetricPointSpace S n) := by
  let _ : IsClosedImmersion (symmetricCycleMap S n) := symmetricCycleMap_isClosedImmersion S n
  have hoverSymmetric :
      pullback.fst (ferrersCycleMap S hn) (orderedCycleMap S n) ≫ f =
        pullback.snd (ferrersCycleMap S hn) (orderedCycleMap S n) ≫ orderedToSymmetricPointSpace S n := by
    apply (cancel_mono (symmetricCycleMap S n)).mp
    rw [Category.assoc, Category.assoc, hf, orderedToSymmetricPointSpace_comp_symmetricCycleMap]
    exact pullback.condition
  have hoverCoefficients :
      pullback.fst f (orderedToSymmetricPointSpace S n) ≫ ferrersCycleMap S hn =
        pullback.snd f (orderedToSymmetricPointSpace S n) ≫ orderedCycleMap S n := by
    rw [← hf, ← orderedToSymmetricPointSpace_comp_symmetricCycleMap S n]
    exact pullback.condition_assoc _
  refine ⟨pullback.lift _ _ hoverSymmetric, pullback.lift _ _ hoverCoefficients, ?_, ?_⟩
  · apply pullback.hom_ext <;> simp
  · apply pullback.hom_ext <;> simp

@[reassoc (attr := simp)]
theorem orderedCoefficientFiberProduct_iso_pullback_hom_fst (hn : 0 < n)
    (f : ferrersScheme S hn ⟶ symmetricPointSpace S n)
    (hf : f ≫ symmetricCycleMap S n = ferrersCycleMap S hn) :
    (orderedCoefficientFiberProduct_iso_pullback S hn f hf).hom ≫
      pullback.fst f (orderedToSymmetricPointSpace S n) =
      pullback.fst (ferrersCycleMap S hn) (orderedCycleMap S n) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem orderedCoefficientFiberProduct_iso_pullback_hom_snd (hn : 0 < n)
    (f : ferrersScheme S hn ⟶ symmetricPointSpace S n)
    (hf : f ≫ symmetricCycleMap S n = ferrersCycleMap S hn) :
    (orderedCoefficientFiberProduct_iso_pullback S hn f hf).hom ≫
      pullback.snd f (orderedToSymmetricPointSpace S n) =
      pullback.snd (ferrersCycleMap S hn) (orderedCycleMap S n) :=
  pullback.lift_snd _ _ _

end Charts

end QtSelection.Geometry.MonomialChart.Atlas
