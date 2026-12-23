import QtSelection.Geometry.MonomialChart.Atlas
import QtSelection.Geometry.MonomialChart.Representable.OverlapTensor
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# A chart overlap as a closed subscheme of the product

The inverse of the first transition determinant is a regular function from the
second chart. Consequently the morphism specified by the two overlap inclusions
is a closed immersion into the product of the charts over the coefficient ring.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (S : Type u) [CommRing S] (w v : ι → ℕ × ℕ)

/-- The map from a chart overlap to the relative product of the two charts. -/
def overlapPair : overlap S w v ⟶ pullback (chartToBase S w) (chartToBase S v) :=
  pullback.lift (inclusion S w v) (transition S w v ≫ inclusion S v w)
    (by rw [Category.assoc, transition_over_base])

theorem overlapPair_isClosedImmersion : IsClosedImmersion (overlapPair S w v) := by
  let f := CommRingCat.ofHom
    (R := CoordinateRing S w ⊗[S] CoordinateRing S v) (S := OverlapRing S w v)
    (overlapTensorMap S w v).toRingHom
  let e : pullback (chartToBase S w) (chartToBase S v) ≅
      Spec (CommRingCat.of (CoordinateRing S w ⊗[S] CoordinateRing S v)) :=
    pullbackSpecIso S (CoordinateRing S w) (CoordinateRing S v)
  have hPair : overlapPair S w v = Spec.map f ≫ e.inv := by
    ext1
    · rw [overlapPair, pullback.lift_fst, Category.assoc]
      change inclusion S w v = Spec.map f ≫
        ((pullbackSpecIso S (CoordinateRing S w) (CoordinateRing S v)).inv ≫ pullback.fst _ _)
      rw [pullbackSpecIso_inv_fst, ← Spec.map_comp]
      unfold inclusion
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      change overlapInclusion S w v a = overlapTensorMap S w v (a ⊗ₜ[S] 1)
      exact (Algebra.TensorProduct.productMap_left_apply _ _ a).symm
    · rw [overlapPair, pullback.lift_snd, Category.assoc, transition_comp_inclusion]
      change Spec.map (CommRingCat.ofHom (otherChartOnOverlap S w v).toRingHom) =
        Spec.map f ≫
          ((pullbackSpecIso S (CoordinateRing S w) (CoordinateRing S v)).inv ≫ pullback.snd _ _)
      rw [pullbackSpecIso_inv_snd, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      change otherChartOnOverlap S w v a = overlapTensorMap S w v (1 ⊗ₜ[S] a)
      exact (Algebra.TensorProduct.productMap_right_apply _ _ a).symm
  rw [hPair]
  have : IsClosedImmersion (Spec.map f) :=
    IsClosedImmersion.spec_of_surjective f (overlapTensorMap_surjective S w v)
  infer_instance

end QtSelection.Geometry.MonomialChart.Atlas
