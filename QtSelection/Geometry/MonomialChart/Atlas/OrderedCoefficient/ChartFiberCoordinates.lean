import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiber

/-!
# The ordered projection from a chart fibre

The affine presentation of the isospectral fibre retains the actual ordered
point projection, including its coordinate functions over a nonreduced base.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable MvPolynomial

universe u

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Raw" => orderedChartRing S D
local notation "Reduced" => reducedOrderedChartRing S D

/-- The labelled polynomial ring maps to the reduced ordered chart ring. -/
def orderedProjectionRingHom : OrderedCoordinateRing S n →+* Reduced :=
  (Ideal.Quotient.mk (nilradical Raw)).comp (orderedChartPointHom S D)

private theorem orderedChartToFiberProduct_toPoints (hn : 0 < n) :
    orderedChartToFiberProduct S hn D ≫ pullback.snd (ferrersCycleMap S hn) (orderedCycleMap S n) =
      Spec.map (CommRingCat.ofHom (orderedChartPointHom S D)) := by
  unfold orderedChartToFiberProduct
  exact IsPullback.lift_fst _ _ _ _

private theorem reducedOrderedChartInclusion_toPoints (hn : 0 < n) :
    reducedOrderedChartInclusion S hn D ≫ reducedOrderedToPoints S hn =
      Spec.map (CommRingCat.ofHom (orderedProjectionRingHom S D)) := by
  simp only [reducedOrderedChartInclusion, reducedOrderedToPoints, Category.assoc,
    schemeReductionMap_comp_assoc, schemeReductionSpecIso_hom_comp_assoc,
    orderedChartToFiberProduct_toPoints, orderedProjectionRingHom, CommRingCat.ofHom_comp, Spec.map_comp]

variable [Algebra ℚ S]

/-- The global ordered-point morphism restricts to the labelled coordinates of a reduced chart. -/
@[reassoc]
theorem isospectralChartInclusion_toOrderedPoints (hn : 0 < n) :
    isospectralChartInclusion S hn D ≫ isospectralToOrderedPoints S hn =
      Spec.map (CommRingCat.ofHom (orderedProjectionRingHom S D)) := by
  rw [isospectralChartInclusion, Category.assoc, isospectralHilbertSchemeIso_hom_toPoints,
    reducedOrderedChartInclusion_toPoints]

variable (R : Type u) [CommRing R] [Algebra (CoordinateRing S (ferrersWords D)) R]

local notation "Fiber" => orderedChartFiberRing S D R
local notation "toChart" => Spec.algebraMap Chart R
local notation "includeReduced" =>
  (Algebra.TensorProduct.includeRight (R := Chart) : Reduced →ₐ[Chart] Fiber)

/-- The labelled polynomial ring maps to the coordinate algebra of the actual base-changed chart. -/
def orderedChartFiberProjectionRingHom : OrderedCoordinateRing S n →+* Fiber :=
  (includeReduced).toRingHom.comp (orderedProjectionRingHom S D)

omit [Algebra ℚ S] in
@[simp]
theorem orderedChartFiberProjectionRingHom_X (i : OrderedLabel.{u} n × Bool) :
    orderedChartFiberProjectionRingHom S D R (X i) = orderedChartFiberCoordinate S D R i := rfl

omit [Algebra ℚ S] in
@[simp]
theorem orderedChartFiberProjectionRingHom_C [Algebra S R]
    [IsScalarTower S (CoordinateRing S (ferrersWords D)) R] (a : S) :
    orderedChartFiberProjectionRingHom S D R (C a) = algebraMap R Fiber (algebraMap S R a) := by
  have h := orderedChartCoefficient_relation S D
    (algebraMap S (MvPolynomial (CycleIndex.{u} n) S) a)
  rw [AlgHom.commutes, AlgHom.commutes, MvPolynomial.algebraMap_eq] at h
  change (includeReduced) (Ideal.Quotient.mk _ (orderedChartPointHom S D (C a))) = _
  rw [← h]
  change (includeReduced) (algebraMap Chart Reduced (algebraMap S Chart a)) = _
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply Chart R Fiber,
    ← IsScalarTower.algebraMap_apply S Chart R]

/-- The affine chart-fibre isomorphism, with explicit pullback comparison maps. -/
def isospectralChartFiberCoordinateIso (hn : 0 < n) :
    pullback (toChart ≫ ferrersChartInclusion S hn D) (isospectralToHilbert S hn) ≅
      Spec (CommRingCat.of Fiber) :=
  ((IsPullback.of_hasPullback toChart (reducedOrderedChartToChart S D)).flip.paste_horiz
    (isospectralChartInclusion_isPullback S hn D)).flip.isoPullback.symm ≪≫
    pullback.congrHom rfl (reducedOrderedChartToChart_eq S D) ≪≫
    pullbackSpecIso Chart R Reduced

/-- Under the affine comparison, the ordered projection uses the original labelled coordinates. -/
@[reassoc]
theorem isospectralChartFiberCoordinateIso_inv_toOrderedPoints (hn : 0 < n) :
    (isospectralChartFiberCoordinateIso S D R hn).inv ≫ pullback.snd _ _ ≫ isospectralToOrderedPoints S hn =
      Spec.map (CommRingCat.ofHom (orderedChartFiberProjectionRingHom S D R)) := by
  unfold isospectralChartFiberCoordinateIso
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, IsPullback.isoPullback_hom_snd_assoc,
    isospectralChartInclusion_toOrderedPoints, pullback.congrHom_inv, pullback.lift_snd_assoc,
    Category.id_comp, pullbackSpecIso_inv_snd_assoc]
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

/-- Under the affine comparison, the first projection is the fibre structure map. -/
@[reassoc]
theorem isospectralChartFiberCoordinateIso_inv_fst (hn : 0 < n) :
    (isospectralChartFiberCoordinateIso S D R hn).inv ≫ pullback.fst _ _ =
      Spec.algebraMap R Fiber := by
  unfold isospectralChartFiberCoordinateIso
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, IsPullback.isoPullback_hom_fst,
    pullback.congrHom_inv, pullback.lift_fst, Category.comp_id]
  exact pullbackSpecIso_inv_fst' Chart R Reduced

end QtSelection.Geometry.MonomialChart.Atlas
