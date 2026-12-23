import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberCoordinates
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberRelabel
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.Lift

/-!
# The restriction of geometric label permutations to a chart fibre
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable MvPolynomial

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ} (hn : 0 < n)

@[reassoc (attr := simp)]
theorem isospectralRelabelIso_hom_toOrderedPoints (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    (isospectralRelabelIso S hn σ).hom ≫ isospectralToOrderedPoints S hn =
      isospectralToOrderedPoints S hn ≫ orderedPointRelabel S σ := by
  have hInv : (isospectralHilbertSchemeIso S hn).inv ≫ reducedOrderedToPoints S hn =
      isospectralToOrderedPoints S hn := by
    rw [← isospectralHilbertSchemeIso_hom_toPoints, Iso.inv_hom_id_assoc]
  simp only [isospectralRelabelIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    isospectralHilbertSchemeIso_hom_toPoints, reducedOrderedRelabelIso_hom_toPoints, reassoc_of% hInv]

variable (D : FerrersIndex.{u} n) (R : Type u) [CommRing R] [Algebra (CoordinateRing S (ferrersWords D)) R]

local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Fiber" => orderedChartFiberRing S D R
local notation "base" => Spec.algebraMap Chart R ≫ ferrersChartInclusion S hn D
local notation "ActualFiber" => pullback base (isospectralToHilbert S hn)

/-- Relabelling on the actual base-changed isospectral scheme. -/
def isospectralChartFiberRelabelMap (σ : Equiv.Perm (OrderedLabel.{u} n)) : ActualFiber ⟶ ActualFiber :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (isospectralRelabelIso S hn σ).hom) (by
    rw [Category.assoc, isospectralRelabelIso_hom_toHilbert, pullback.condition])

variable [Algebra S R] [IsScalarTower S (CoordinateRing S (ferrersWords D)) R]

omit [Algebra ℚ S] in
private theorem orderedChartFiberProjectionRingHom_relabel (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    (orderedChartFiberRelabel S D R σ).toRingHom.comp (orderedChartFiberProjectionRingHom S D R) =
      (orderedChartFiberProjectionRingHom S D R).comp
        (MvPolynomial.rename (R := S) fun i : OrderedLabel.{u} n × Bool ↦ (σ i.1, i.2)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change orderedChartFiberRelabel S D R σ (orderedChartFiberProjectionRingHom S D R (C a)) =
      orderedChartFiberProjectionRingHom S D R
        (rename (R := S) (fun i : OrderedLabel.{u} n × Bool ↦ (σ i.1, i.2)) (C a))
    rw [rename_C, orderedChartFiberProjectionRingHom_C, AlgHom.commutes]
  · intro i
    change orderedChartFiberRelabel S D R σ (orderedChartFiberProjectionRingHom S D R (X i)) =
      orderedChartFiberProjectionRingHom S D R
        (rename (R := S) (fun i : OrderedLabel.{u} n × Bool ↦ (σ i.1, i.2)) (X i))
    rw [rename_X, orderedChartFiberProjectionRingHom_X, orderedChartFiberProjectionRingHom_X,
      orderedChartFiberRelabel_coordinate]

/-- The explicit affine action is exactly the restriction of global label permutations. -/
theorem isospectralChartFiberCoordinateIso_relabel (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    Spec.map (CommRingCat.ofHom (orderedChartFiberRelabel S D R σ).toRingHom) ≫
        (isospectralChartFiberCoordinateIso S D R hn).inv =
      (isospectralChartFiberCoordinateIso S D R hn).inv ≫ isospectralChartFiberRelabelMap S hn D R σ := by
  have hBase : Spec.map (CommRingCat.ofHom (orderedChartFiberRelabel S D R σ).toRingHom) ≫
      Spec.algebraMap R Fiber = Spec.algebraMap R Fiber :=
    spec_algHom_comp_algebraMap (orderedChartFiberRelabel S D R σ)
  have hFirst := calc
    (Spec.map (CommRingCat.ofHom (orderedChartFiberRelabel S D R σ).toRingHom) ≫
        (isospectralChartFiberCoordinateIso S D R hn).inv) ≫ pullback.fst _ _ =
      Spec.algebraMap R Fiber := by
        rw [Category.assoc, isospectralChartFiberCoordinateIso_inv_fst, hBase]
    _ = ((isospectralChartFiberCoordinateIso S D R hn).inv ≫ isospectralChartFiberRelabelMap S hn D R σ) ≫
        pullback.fst _ _ := by
        rw [Category.assoc, isospectralChartFiberRelabelMap, pullback.lift_fst,
          isospectralChartFiberCoordinateIso_inv_fst]
  apply pullback.hom_ext
  · exact hFirst
  · apply isospectral_hom_ext S hn
    · simpa only [Category.assoc, ← pullback.condition] using congrArg (· ≫ base) hFirst
    · simp only [Category.assoc, isospectralChartFiberRelabelMap, pullback.lift_snd_assoc,
        isospectralRelabelIso_hom_toOrderedPoints, isospectralChartFiberCoordinateIso_inv_toOrderedPoints,
        isospectralChartFiberCoordinateIso_inv_toOrderedPoints_assoc, orderedPointRelabel]
      simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, orderedChartFiberProjectionRingHom_relabel]

end QtSelection.Geometry.MonomialChart.Atlas
