import QtSelection.Geometry.Blowup.GlueCharts
import QtSelection.Geometry.Blowup.ReesFieldLifts
import QtSelection.Geometry.Blowup.ReesIntegral
import QtSelection.Geometry.Column.CurvilinearChart
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.AlternantProjCharts
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedProper

/-!
# Gluing the Ferrers charts over the ordered plane
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open QtSelection.Algebra.Rees QtSelection.Geometry.Blowup

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] {n : ℕ} (hn : 0 < n)

local notation "B" => OrderedCoordinateRing K n
local notation "I" => orderedAlternatingIdeal K n
local notation "X" => isospectralHilbertScheme K hn
local notation "Y" => orderedAlternatingBlowup K n
local notation "W" => Spec (CommRingCat.of (FractionRing B))
local notation "p" => isospectralToOrderedPoints K hn
local notation "q" => reesProjection I
local notation "gen" => orderedConfigurationGenericPoint K n

/-- The chart identifications glue over the ordered plane once the generic
ordered configuration has at most one lift to the Rees Proj. -/
theorem exists_isospectralAlternatingBlowupIso_of_genericUniqueness
    (hUnique : ∀ g h : W ⟶ Y, g ≫ q = gen → h ≫ q = gen → g = h) :
    ∃ e : X ≅ Y, e.hom ≫ q = p ∧ ∀ D : FerrersIndex.{u} n,
      isospectralChartInclusion K hn D ≫ e.hom = isospectralChartToAlternatingBlowup K hn D := by
  let D₀ : FerrersIndex.{u} n := QtSelection.Geometry.Column.curvilinearColumnIndex n
  let δ₀ := orderedPolynomialAlternant K (ferrersWords D₀)
  let : IsIntegral Y := reesProj_isIntegral I δ₀
    (orderedPolynomialFerrersAlternant_mem_alternatingIdeal K D₀)
    (orderedPolynomialFerrersAlternant_ne_zero K D₀ hn)
  let U := isospectralFerrersOpenCover K hn
  let a (D : FerrersIndex.{u} n) := isospectralChartToAlternatingBlowup K hn D
  let w (D : FerrersIndex.{u} n) := isospectralChartGenericPoint K D hn
  let x := w D₀ ≫ isospectralChartInclusion K hn D₀
  let y := w D₀ ≫ a D₀
  let : Nonempty (Spec (CommRingCat.of (reducedOrderedChartRing K D₀))) := ⟨w D₀ default⟩
  let : IsDominant (isospectralChartInclusion K hn D₀) := ⟨
    (isospectralChartInclusion K hn D₀).isOpenEmbedding.isOpen_range.dense
      (Set.range_nonempty (isospectralChartInclusion K hn D₀))⟩
  let : IsDominant (a D₀) := ⟨(a D₀).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty (a D₀))⟩
  let hChartOpen : ∀ i : U.I₀, IsOpenImmersion (a i) := fun i ↦
    isospectralChartToAlternatingBlowup_isOpenImmersion K hn i
  let hDominantX : IsDominant x := by
    change IsDominant (w D₀ ≫ isospectralChartInclusion K hn D₀)
    infer_instance
  let hDominantY : IsDominant y := by
    change IsDominant (w D₀ ≫ a D₀)
    infer_instance
  have hx (D : FerrersIndex.{u} n) : w D ≫ isospectralChartInclusion K hn D = x := by
    apply isospectralGenericPoint_eq K hn
    · rw [Category.assoc]
      exact isospectralChartGenericPoint_toOrdered K D hn
    · change (w D₀ ≫ isospectralChartInclusion K hn D₀) ≫ p = gen
      rw [Category.assoc]
      exact isospectralChartGenericPoint_toOrdered K D₀ hn
  have hyBase (D : FerrersIndex.{u} n) : (w D ≫ a D) ≫ q = gen := by
    change (w D ≫ isospectralChartToAlternatingBlowup K hn D) ≫ q = gen
    rw [Category.assoc, isospectralChartToAlternatingBlowup_comp_projection]
    exact isospectralChartGenericPoint_toOrdered K D hn
  have hy (D : FerrersIndex.{u} n) : w D ≫ a D = y := hUnique _ _ (hyBase D) (hyBase D₀)
  exact @exists_isoOfProperChartMaps_of_commonDominantPoint X Y (orderedPointSpace K n) W
    U a inferInstance inferInstance hChartOpen p q inferInstance inferInstance
    (isospectralChartToAlternatingBlowup_comp_projection K hn) x y hDominantX hDominantY w hx hy

/-- The actual reduced isospectral scheme is the blowup of the ordered
plane along the ordinary alternating ideal, over ordered points. -/
theorem exists_isospectralAlternatingBlowupIso :
    ∃ e : X ≅ Y, e.hom ≫ q = p ∧ ∀ D : FerrersIndex.{u} n,
      isospectralChartInclusion K hn D ≫ e.hom = isospectralChartToAlternatingBlowup K hn D := by
  let D : FerrersIndex.{u} n := QtSelection.Geometry.Column.curvilinearColumnIndex n
  let δ := orderedPolynomialAlternant K (ferrersWords D)
  exact exists_isospectralAlternatingBlowupIso_of_genericUniqueness K hn
    (reesProj_fieldLift_unique_of_isDominant I δ
      (orderedPolynomialFerrersAlternant_mem_alternatingIdeal K D)
      (orderedPolynomialFerrersAlternant_ne_zero K D hn) gen)

end QtSelection.Geometry.MonomialChart.Atlas
