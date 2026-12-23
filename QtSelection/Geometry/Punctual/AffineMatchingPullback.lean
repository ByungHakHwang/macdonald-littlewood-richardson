import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.MatchingAlgebra

/-!
# The affine ordered pullback is a matching quotient
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry.Punctual

universe u

noncomputable section

variable {P A B : Type u} [CommRing P] [CommRing A] [CommRing B]
variable [Algebra P A] [Algebra P B]

/-- The affine pullback along a surjective ordered-coordinate map is
the quotient of the first ring by the mapped defining relations. -/
def affineMatchingPullbackIso (hB : Function.Surjective (algebraMap P B)) :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap P A)))
      (Spec.map (CommRingCat.ofHom (algebraMap P B))) ≅
      Spec (CommRingCat.of (A ⧸ (RingHom.ker (algebraMap P B)).map (algebraMap P A))) :=
  pullbackSpecIso P A B ≪≫ Scheme.Spec.mapIso (MonomialChart.Atlas.orderedMatchingEquiv P A B hB).symm.toRingEquiv.toCommRingCatIso.op

/-- The first pullback projection is the matching quotient map. -/
@[reassoc]
theorem affineMatchingPullbackIso_inv_fst (hB : Function.Surjective (algebraMap P B)) :
    (affineMatchingPullbackIso (A := A) hB).inv ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap P A)))
        (Spec.map (CommRingCat.ofHom (algebraMap P B))) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker (algebraMap P B)).map
        (algebraMap P A)))) := by
  simp only [affineMatchingPullbackIso, Iso.trans_inv, Category.assoc, pullbackSpecIso_inv_fst']
  change Spec.map (CommRingCat.ofHom (MonomialChart.Atlas.orderedMatchingEquiv P A B hB).toRingEquiv.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[P] B))) = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext a
  change (MonomialChart.Atlas.orderedMatchingEquiv P A B hB) (algebraMap A (A ⊗[P] B) a) =
    Ideal.Quotient.mk ((RingHom.ker (algebraMap P B)).map (algebraMap P A)) a
  exact (MonomialChart.Atlas.orderedMatchingEquiv P A B hB).commutes a

end

end QtSelection.Geometry.Punctual
