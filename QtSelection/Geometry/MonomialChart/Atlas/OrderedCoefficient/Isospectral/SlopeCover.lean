import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.SlopeOpen

/-!
# An affine cover with fixed Ferrers chart and separating slope

Each affine source for splitting a separated isospectral family carries a
Ferrers chart and one rational slope whose cross-block differences are units.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n m : ℕ} (h : 0 < n + m)

/-- A Ferrers chart, a slope, and an affine neighborhood subordinate to both. -/
structure IsospectralSlopeChart where
  diagram : FerrersIndex.{u} (n + m)
  slope : ℚ
  openSet : (isospectralBlocksSeparatedOpen S h : Scheme).Opens
  isAffine : IsAffineOpen openSet
  chart_le : openSet ≤
    ((isospectralBlocksSeparatedOpen S h).ι ≫ isospectralToHilbert S h) ⁻¹ᵁ
      (ferrersChartInclusion S h diagram).opensRange
  slope_le : openSet ≤ (isospectralBlocksSeparatedOpen S h).ι ⁻¹ᵁ isospectralSlopeOpen S h slope

/-- Every point of the separated scheme admits an affine slope chart. -/
theorem exists_isospectralSlopeChart (x : (isospectralBlocksSeparatedOpen S h : Scheme)) :
    ∃ i : IsospectralSlopeChart S h, x ∈ i.openSet := by
  let U := isospectralBlocksSeparatedOpen S h
  let p := U.ι ≫ isospectralToHilbert S h
  obtain ⟨D, y, hy⟩ := chartInGlued_jointly_surjective S ferrersWords
    (ferrersWords_hasOne h) (p x)
  have hFerrers : x ∈ p ⁻¹ᵁ (ferrersChartInclusion S h D).opensRange :=
    ⟨y, hy⟩
  have hx : U.ι x ∈ isospectralBlocksSeparatedOpen S h := by
    change U.ι x ∈ (U : Set (isospectralHilbertScheme S h))
    rw [← Scheme.Opens.range_ι]
    exact ⟨x, rfl⟩
  rw [isospectralBlocksSeparatedOpen_eq_iSup_slopeOpen] at hx
  obtain ⟨s, hs⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  have hx' : x ∈ (p ⁻¹ᵁ (ferrersChartInclusion S h D).opensRange) ⊓
      (U.ι ⁻¹ᵁ isospectralSlopeOpen S h s) := ⟨hFerrers, hs⟩
  obtain ⟨V, hV, hxV, hle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    (U : Scheme).isBasis_affineOpens hx'
  exact ⟨⟨D, s, V, hV, hle.trans inf_le_left, hle.trans inf_le_right⟩, hxV⟩

/-- The affine cover indexed by simultaneous Ferrers and rational slope neighborhoods. -/
def isospectralSlopeCover : (isospectralBlocksSeparatedOpen S h : Scheme).AffineOpenCover :=
  Scheme.AffineOpenCover.ofIsOpenCover (fun i : IsospectralSlopeChart S h ↦ i.openSet)
    (TopologicalSpace.IsOpenCover.mk (by
      apply top_unique
      intro x _
      exact TopologicalSpace.Opens.mem_iSup.mpr (exists_isospectralSlopeChart S h x)))
    (fun i ↦ i.isAffine)

private theorem isospectralSlopeCover_mem (i : IsospectralSlopeChart S h)
    (x : Spec ((isospectralSlopeCover S h).X i)) :
    (isospectralSlopeCover S h).f i x ∈ i.openSet := by
  change i.isAffine.fromSpec x ∈ (i.openSet : Set (isospectralBlocksSeparatedOpen S h : Scheme))
  rw [← i.isAffine.range_fromSpec]
  exact ⟨x, rfl⟩

/-- The slope chart followed by the inclusion in the isospectral scheme. -/
abbrev isospectralSlopeChartToIsospectral (i : IsospectralSlopeChart S h) :
    Spec ((isospectralSlopeCover S h).X i) ⟶ isospectralHilbertScheme S h :=
  (isospectralSlopeCover S h).f i ≫ (isospectralBlocksSeparatedOpen S h).ι

/-- The Hilbert component of an affine slope chart factors through its Ferrers chart. -/
def isospectralSlopeChartToFerrersChart (i : IsospectralSlopeChart S h) :
    Spec ((isospectralSlopeCover S h).X i) ⟶ chart S (ferrersWords i.diagram) :=
  IsOpenImmersion.lift (ferrersChartInclusion S h i.diagram)
    (isospectralSlopeChartToIsospectral S h i ≫ isospectralToHilbert S h) (by
      rintro _ ⟨x, rfl⟩
      exact i.chart_le (isospectralSlopeCover_mem S h i x))

@[reassoc (attr := simp)]
theorem isospectralSlopeChartToFerrersChart_comp_inclusion (i : IsospectralSlopeChart S h) :
    isospectralSlopeChartToFerrersChart S h i ≫ ferrersChartInclusion S h i.diagram =
      isospectralSlopeChartToIsospectral S h i ≫ isospectralToHilbert S h :=
  IsOpenImmersion.lift_fac _ _ _

/-- The evaluation of ordered coordinates on the affine slope chart. -/
abbrev isospectralSlopeChartOrderedCoordinates (i : IsospectralSlopeChart S h) :
    OrderedCoordinateRing S (n + m) →+* (isospectralSlopeCover S h).X i :=
  (Spec.preimage (isospectralSlopeChartToIsospectral S h i ≫ isospectralToOrderedPoints S h)).hom

/-- All cross-block projected differences are units in the coordinate ring of the chart. -/
theorem isUnit_isospectralSlopeChart_crossDifference (i : IsospectralSlopeChart S h)
    (j : OrderedLabel.{u} n) (k : OrderedLabel.{u} m) :
    IsUnit (isospectralSlopeChartOrderedCoordinates S h i
      (orderedPencilCrossDifference S i.slope j k)) :=
  isUnit_orderedPencilCrossDifference_of_mem_slopeOpen S h i.slope
    (isospectralSlopeChartToIsospectral S h i)
    (fun x ↦ i.slope_le (isospectralSlopeCover_mem S h i x)) j k

end QtSelection.Geometry.MonomialChart.Atlas
