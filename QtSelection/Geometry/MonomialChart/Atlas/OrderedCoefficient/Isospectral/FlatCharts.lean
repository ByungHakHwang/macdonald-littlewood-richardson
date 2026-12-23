import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FiniteFreeCover

/-!
# Pulling flatness back to the affine ordered charts
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ} (hn : 0 < n) (D : FerrersIndex.{u} n)

/-- Flatness of the finite isospectral projection gives flatness of the
coordinate algebra on every ordered Ferrers chart. -/
theorem reducedOrderedChartRing_flat_of_isospectralToHilbert_flat [Flat (isospectralToHilbert S hn)] :
    Module.Flat (CoordinateRing S (ferrersWords D)) (reducedOrderedChartRing S D) := by
  let h := isospectralChartInclusion_isPullback S hn D
  have hf : Flat (reducedOrderedChartToChart S D) := by
    rw [← h.isoPullback_hom_snd]
    infer_instance
  rw [reducedOrderedChartToChart_eq, Flat.SpecMap_iff] at hf
  exact RingHom.flat_algebraMap_iff.mp (show (algebraMap (CoordinateRing S (ferrersWords D))
    (reducedOrderedChartRing S D)).Flat from hf)

end QtSelection.Geometry.MonomialChart.Atlas
