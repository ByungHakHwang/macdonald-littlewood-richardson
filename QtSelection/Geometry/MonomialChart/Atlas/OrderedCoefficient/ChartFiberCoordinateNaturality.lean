import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberCoordinates

/-!
# Naturality of the actual ordered affine fibre coordinates
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

set_option quotPrecheck false

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n)
  (R : Type u) [CommRing R] [Algebra (CoordinateRing S (ferrersWords D)) R]

local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing S D
local notation "F[" A "]" => orderedChartFiberRing S D A
local notation "p[" A "]" => (isospectralChartFiberCoordinateIso S D A hn).inv ≫ pullback.snd _ _
local notation "ι" => isospectralChartInclusion S hn D

variable [Algebra ℚ S]

/-- In the affine fibre presentation the projection to the isospectral
scheme uses the reduced ordered chart tensor factor. -/
@[reassoc]
theorem isospectralChartFiberCoordinateIso_inv_snd :
    p[R] = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : Reduced →ₐ[Chart] F[R]).toRingHom) ≫ ι := by
  unfold isospectralChartFiberCoordinateIso
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, IsPullback.isoPullback_hom_snd,
    pullback.congrHom_inv, pullback.map, pullback.lift_snd_assoc, Category.id_comp,
    pullbackSpecIso_inv_snd_assoc]
  rfl

variable (T : Type u) [CommRing T] [Algebra (CoordinateRing S (ferrersWords D)) T]

omit [Algebra ℚ S] in
/-- The coefficient map of the actual ordered affine fibre is the tensor
product map on its coefficient factor. -/
def orderedChartFiberCoefficientHom (f : R →ₐ[Chart] T) : F[R] →ₐ[Chart] F[T] :=
  Algebra.TensorProduct.map f (AlgHom.id Chart Reduced)

omit [Algebra ℚ S] in
/-- The projection of the ordered affine fibre to its coefficient
spectrum commutes with the coefficient map. -/
@[reassoc]
theorem orderedChartFiberCoefficientHom_specMap_algebraMap (f : R →ₐ[Chart] T) :
    Spec.map (CommRingCat.ofHom (orderedChartFiberCoefficientHom S D R T f).toRingHom) ≫ Spec.algebraMap R F[R] =
      Spec.algebraMap T F[T] ≫ Spec.map (CommRingCat.ofHom f.toRingHom) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change (orderedChartFiberCoefficientHom S D R T f) (r ⊗ₜ[Chart] (1 : Reduced)) = f r ⊗ₜ[Chart] (1 : Reduced)
  rw [orderedChartFiberCoefficientHom, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

/-- Changing the affine base coefficients commutes with the actual
projection to the isospectral scheme. -/
@[reassoc]
theorem isospectralChartFiberCoordinateIso_inv_snd_naturality (f : R →ₐ[Chart] T) :
    Spec.map (CommRingCat.ofHom (orderedChartFiberCoefficientHom S D R T f).toRingHom) ≫ p[R] = p[T] := by
  rw [isospectralChartFiberCoordinateIso_inv_snd S D hn R,
    isospectralChartFiberCoordinateIso_inv_snd S D hn T, ← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change (orderedChartFiberCoefficientHom S D R T f) ((1 : R) ⊗ₜ[Chart] a) = (1 : T) ⊗ₜ[Chart] a
  rw [orderedChartFiberCoefficientHom, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]

end QtSelection.Geometry.MonomialChart.Atlas
