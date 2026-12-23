import QtSelection.Geometry.Punctual.OpenCoverDimension
import QtSelection.Geometry.Punctual.OriginChartScheme

/-!
# Dimension of the punctual Hilbert scheme from its affine charts
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Topology

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ}

private theorem punctualHilbert_topologicalKrullDim_eq_iSup_charts (hn : 0 < n) :
    topologicalKrullDim (punctualHilbert S hn) =
      ⨆ D : FerrersIndex.{u} n, topologicalKrullDim (punctualHilbertChart S D hn) :=
  Punctual.topologicalKrullDim_eq_iSup_of_openCover
    (fun (D : FerrersIndex.{u} n) ↦ fun y : punctualHilbertChart S D hn ↦
      punctualHilbertChartInclusion S D hn y)
    (fun D ↦ (punctualHilbertChartInclusion S D hn).isOpenEmbedding)
    (punctualHilbertChart_jointly_surjective S hn)

/-- The dimension of the punctual Hilbert scheme is the supremum of the
dimensions of the affine chart quotients by the full cycle equations. -/
theorem punctualHilbert_topologicalKrullDim_eq_iSup_cycleCharts (hn : 0 < n) :
    topologicalKrullDim (punctualHilbert S hn) = ⨆ D : FerrersIndex.{u} n,
      ringKrullDim (CoordinateRing S (ferrersWords D) ⧸ punctualCycleIdeal S D) := by
  rw [punctualHilbert_topologicalKrullDim_eq_iSup_charts S hn]
  apply iSup_congr
  intro D
  let e := (punctualHilbertChartSpecIso S D hn).hom
  rw [e.homeomorph.isHomeomorph.topologicalKrullDim_eq e]
  exact PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _

end QtSelection.Geometry.MonomialChart.Atlas
