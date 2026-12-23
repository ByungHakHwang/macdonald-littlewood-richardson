import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ReducedChart
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-!
# Finite-free ordered algebras on a Ferrers cover

A flat reduced ordered algebra on each chart proves flatness of the actual
isospectral projection. A common free chart rank gives its global pointwise rank.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ} (hn : 0 < n)

/-- Flatness over every Ferrers chart gives flatness of the isospectral projection. -/
theorem isospectralToHilbert_flat_of_orderedChart_flat
    (hFlat : ∀ D : FerrersIndex.{u} n,
      Module.Flat (CoordinateRing S (ferrersWords D)) (reducedOrderedChartRing S D)) :
    Flat (isospectralToHilbert S hn) := by
  let cover := (glueData S ferrersWords (ferrersWords_hasOne hn)).openCover
  let _ : IsZariskiLocalAtTarget (@AlgebraicGeometry.Flat.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := @RingHom.Flat)
  refine IsZariskiLocalAtTarget.of_openCover (P := @AlgebraicGeometry.Flat.{u})
    (f := isospectralToHilbert S hn) cover ?_
  intro j
  change FerrersIndex.{u} n at j
  change Flat (pullback.snd (isospectralToHilbert S hn) (ferrersChartInclusion S hn j))
  let h := isospectralChartInclusion_isPullback S hn j
  let e := h.isoPullback
  have he : e.inv ≫ reducedOrderedChartToChart S j =
      pullback.snd (isospectralToHilbert S hn) (ferrersChartInclusion S hn j) :=
    (congrArg (e.inv ≫ ·) h.isoPullback_hom_snd.symm).trans (Iso.inv_hom_id_assoc e _)
  rw [← he]
  let : Flat (reducedOrderedChartToChart S j) := by
    rw [reducedOrderedChartToChart_eq, Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr (hFlat j)
  infer_instance

/-- Freeness over every Ferrers chart implies flatness of the isospectral projection. -/
theorem isospectralToHilbert_flat_of_orderedChart_free
    (hFree : ∀ D : FerrersIndex.{u} n,
      Module.Free (CoordinateRing S (ferrersWords D)) (reducedOrderedChartRing S D)) :
    Flat (isospectralToHilbert S hn) :=
  isospectralToHilbert_flat_of_orderedChart_flat S hn fun D ↦ by
    let := hFree D
    infer_instance

/-- The rank of the finite isospectral projection agrees with a common stalk
rank of the reduced ordered algebras on the Ferrers cover. -/
theorem isospectralToHilbert_finrank_of_orderedChart_free_rank
    (hFree : ∀ D : FerrersIndex.{u} n,
      Module.Free (CoordinateRing S (ferrersWords D)) (reducedOrderedChartRing S D))
    (r : ℕ) (hRank : ∀ (D : FerrersIndex.{u} n)
      (p : PrimeSpectrum (CoordinateRing S (ferrersWords D))),
        Module.rankAtStalk (R := CoordinateRing S (ferrersWords D)) (reducedOrderedChartRing S D) p = r)
    (y : ferrersScheme S hn) : (isospectralToHilbert S hn).finrank y = r := by
  let cover := (glueData S ferrersWords (ferrersWords_hasOne hn)).openCover
  let j : FerrersIndex.{u} n := cover.idx y
  obtain ⟨p, hp⟩ := cover.covers y
  change PrimeSpectrum (CoordinateRing S (ferrersWords j)) at p
  change ferrersChartInclusion S hn j p = y at hp
  let : Flat (isospectralToHilbert S hn) := isospectralToHilbert_flat_of_orderedChart_free S hn hFree
  have hr : (reducedOrderedChartToChart S j).finrank p = r := by
    rw [reducedOrderedChartToChart_eq]
    let : Module.Finite (CoordinateRing S (ferrersWords j)) (reducedOrderedChartRing S j) :=
      reducedOrderedChartRing_finite S j hn
    let : Module.Free (CoordinateRing S (ferrersWords j)) (reducedOrderedChartRing S j) := hFree j
    rw [Scheme.Hom.finrank_SpecMap_algebraMap]
    exact hRank j p
  calc
    _ = (isospectralToHilbert S hn).finrank (ferrersChartInclusion S hn j p) :=
      congrArg (isospectralToHilbert S hn).finrank hp.symm
    _ = (reducedOrderedChartToChart S j).finrank p :=
      (Scheme.Hom.finrank_of_isPullback _ _ _ _ (isospectralChartInclusion_isPullback S hn j) p).symm
    _ = _ := hr

end QtSelection.Geometry.MonomialChart.Atlas
