import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedChartCanonicalDual
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedCompatibleChart
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedRawReducedGlobal

/-!
# Tensor-product coordinates on the actual ordered nested incidence
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]
  (k : ℕ) (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))

local notation "BaseChart" => CoordinateRing K (ferrersWords D)
local notation "NestedChart" => nestedChartRing K D E
local notation "Ordered" => nestedOrderedChartTensorRing K D E
local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "j" => nestedChartToGlobal K D E hn hm
local notation "a" => orderedNestedFirstToNested K k
local notation "x" => orderedNestedFirstToSmall K k
local notation "p" => nestedHilbertFirstProjection K (k + 1) ((k + 1) + 1)
local notation "ρ" => isospectralToHilbert K hn
local notation "b" => Spec.algebraMap BaseChart NestedChart
local notation "ι" => ferrersChartInclusion K hn D

omit [Algebra ℚ K] [IsAlgClosed K] in
/-- The first projection from a nested chart uses its smaller Ferrers
coefficient homomorphism. -/
theorem nestedChartToGlobal_comp_firstProjection : j ≫ p = b ≫ ι := by
  change j ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1) ≫ pullback.fst _ _ = _
  rw [nestedChartToGlobal_inclusion_assoc]
  change Spec.map (CommRingCat.ofHom (nestedChartQuotient K D E).toRingHom) ≫
    chartPairInclusion K D E hn hm ≫ pullback.fst _ _ = _
  rw [chartPairInclusion_fst, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

variable [hFlat : Flat (isospectralToHilbert K (Nat.succ_pos k))]

include hFlat

/-- Under smaller-length flatness, the actual ordered incidence over the
ordinary nested incidence is the base change of the smaller ordered cover. -/
theorem orderedNestedFirst_isPullback_of_smallerFlat : IsPullback x a ρ p := by
  let : IsReduced (orderedNestedFirstRaw K k) := orderedNestedFirstRaw_isReduced_of_smaller_flat K k
  exact ((IsPullback.of_hasPullback p ρ).flip).of_iso' (orderedNestedFirstReductionIsoRaw K k)
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [orderedNestedFirstReductionIsoRaw_hom]) (by simp [orderedNestedFirstReductionIsoRaw_hom])
    (by simp) (by simp)

private theorem orderedNestedCompatibleChart_tensorPullback :
    IsPullback (pullback.snd j a ≫ x) (pullback.fst j a) ρ (b ≫ ι) := by
  rw [← nestedChartToGlobal_comp_firstProjection K k D E]
  exact (IsPullback.of_hasPullback j a).flip.paste_horiz
    (orderedNestedFirst_isPullback_of_smallerFlat K k)

/-- The chosen open of the actual ordered nested scheme is the spectrum of
the ordered tensor algebra used in the determinant calculation. -/
def orderedNestedCompatibleChartTensorIso :
    orderedNestedCompatibleChart K k D E ≅ Spec (CommRingCat.of Ordered) :=
  (orderedNestedCompatibleChart_tensorPullback K k D E).flip.isoPullback ≪≫
    isospectralChartFiberCoordinateIso K D NestedChart hn

@[reassoc]
theorem orderedNestedCompatibleChartTensorIso_inv_fst :
    (orderedNestedCompatibleChartTensorIso K k D E).inv ≫ pullback.fst j a =
      Spec.algebraMap NestedChart Ordered := by
  rw [orderedNestedCompatibleChartTensorIso, Iso.trans_inv, Category.assoc,
    IsPullback.isoPullback_inv_fst]
  exact isospectralChartFiberCoordinateIso_inv_fst K D NestedChart hn

end QtSelection.Geometry.MonomialChart.Atlas
