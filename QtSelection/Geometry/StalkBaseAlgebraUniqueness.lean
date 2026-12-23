import QtSelection.Geometry.AffineBaseStalk

/-!
# Characterizing the base algebra structure on a literal stalk
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace QtSelection.Geometry

/-- The structural ring map on the stalk gives the original map from the
spectrum of the stalk to the coefficient affine scheme. -/
theorem specMap_structureStalkMap {K : CommRingCat.{u}} {X : Scheme.{u}}
    (π : X ⟶ Spec K) (x : X) :
    Spec.map (structureStalkMap π x) = X.fromSpecStalk x ≫ π := by
  rw [structureStalkMap, ← Category.assoc, Spec.map_comp, ← Spec.fromSpecStalk_eq,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

/-- An algebra on the literal stalk is determined by requiring its
structure morphism to be the restriction of the original morphism. -/
theorem algebra_eq_toAlgebra_structureStalkMap {K : Type u} [CommRing K] {X : Scheme.{u}}
    (π : X ⟶ Spec (CommRingCat.of K)) (x : X) (aK : Algebra K (X.presheaf.stalk x))
    (h : let : Algebra K (X.presheaf.stalk x) := aK
      Spec.algebraMap K (X.presheaf.stalk x) = X.fromSpecStalk x ≫ π) :
    aK = (structureStalkMap π x).hom.toAlgebra := by
  have hs : Spec.map (CommRingCat.ofHom aK.algebraMap) = Spec.map (structureStalkMap π x) :=
    h.trans (specMap_structureStalkMap π x).symm
  have hRing := congrArg CommRingCat.Hom.hom (Spec.map_injective hs)
  exact Algebra.algebra_ext _ _ (DFunLike.congr_fun hRing)

end QtSelection.Geometry
