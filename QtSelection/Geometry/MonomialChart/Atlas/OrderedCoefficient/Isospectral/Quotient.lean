import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.ChartQuotientOpen
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.ChartRelabelCompatibility
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.DistinctImage

/-!
# The isospectral projection is an open quotient by label permutations
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ} (hn : 0 < n)

/-- The isospectral projection is open on the underlying spaces. -/
theorem isospectralToHilbert_isOpenMap : IsOpenMap (isospectralToHilbert S hn) := by
  change topologically @IsOpenMap (isospectralToHilbert S hn)
  let C := (glueData S ferrersWords (ferrersWords_hasOne hn)).openCover
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := topologically @IsOpenMap) C).mpr
  intro D
  have H := isospectralChartInclusion_isPullback S hn D
  have ho : topologically @IsOpenMap (reducedOrderedChartToChart S D) :=
    reducedOrderedChartToChart_isOpenMap S D hn
  rwa [← H.isoPullback_hom_snd,
    MorphismProperty.cancel_left_of_respectsIso (P := topologically @IsOpenMap)] at ho

/-- Two points over the same Hilbert point lie on a common reduced chart
and are related there by a permutation of the labels. -/
theorem isospectralToHilbert_exists_chartRelabel_of_eq (x y : isospectralHilbertScheme S hn)
    (hxy : isospectralToHilbert S hn x = isospectralToHilbert S hn y) :
    ∃ (D : FerrersIndex.{u} n) (p : Spec (CommRingCat.of (reducedOrderedChartRing S D)))
      (σ : Equiv.Perm (OrderedLabel.{u} n)),
      isospectralChartInclusion S hn D p = x ∧
        isospectralChartInclusion S hn D
          (Spec.map (CommRingCat.ofHom (reducedOrderedChartRelabel S D σ).toRingHom) p) = y := by
  let C := (glueData S ferrersWords (ferrersWords_hasOne hn)).openCover
  obtain ⟨D, z, hz⟩ := C.exists_eq (isospectralToHilbert S hn x)
  change ferrersChartInclusion S hn D z = isospectralToHilbert S hn x at hz
  have H := isospectralChartInclusion_isPullback S hn D
  obtain ⟨p, hp, hpz⟩ := Scheme.exists_preimage_of_isPullback H x z hz.symm
  obtain ⟨q, hq, hqz⟩ := Scheme.exists_preimage_of_isPullback H y z (hz.trans hxy).symm
  obtain ⟨σ, hσ⟩ := reducedOrderedChart_exists_relabel_of_toChart_eq S D hn p q (hpz.trans hqz.symm)
  exact ⟨D, p, σ, hp, (congrArg (isospectralChartInclusion S hn D) hσ).trans hq⟩

variable (K : Type u) [Field K] [Algebra ℚ K]

/-- Distinctness on the isospectral scheme is saturated over the Hilbert scheme. -/
theorem isospectralDistinctOpen_eq_preimage_distinctHilbertImage :
    (isospectralDistinctOpen K hn : Set (isospectralHilbertScheme K hn)) =
      (isospectralToHilbert K hn) ⁻¹' distinctHilbertImage K hn := by
  ext x
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨D, p, σ, hp, hσ⟩ := isospectralToHilbert_exists_chartRelabel_of_eq K hn y x hxy
    rw [← hp] at hy
    rw [← hσ]
    exact (isospectralChartInclusion_relabel_mem_distinct_iff K D hn σ p).mpr hy

/-- The Hilbert image of the distinct configurations is open. -/
theorem distinctHilbertImage_isOpen : IsOpen (distinctHilbertImage K hn) :=
  isospectralToHilbert_isOpenMap K hn _ (isospectralDistinctOpen K hn).2

end QtSelection.Geometry.MonomialChart.Atlas
