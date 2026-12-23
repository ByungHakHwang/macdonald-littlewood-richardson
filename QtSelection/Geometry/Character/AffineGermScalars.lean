import QtSelection.Geometry.AffineBaseStalk

/-!
# Scalars of the affine germ of a scheme point
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace QtSelection.Geometry

variable {K R : CommRingCat.{u}} {Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- The original structure map on a stalk represents the structure
morphism composed with the geometric germ. -/
theorem specMap_structureStalkMap (π : Y ⟶ Spec K) (x : Y) :
    Spec.map (structureStalkMap π x) = Y.fromSpecStalk x ≫ π := by
  change Spec.map (StructureSheaf.toStalk K (π x) ≫ π.stalkMap x) = _
  rw [Spec.map_comp, ← Spec.fromSpecStalk_eq']
  exact Scheme.SpecMap_stalkMap_fromSpecStalk π

/-- An affine chart germ preserving the structural morphism commutes with
the original coefficient map to the stalk. -/
theorem affineGerm_comp_scalar (π : Y ⟶ Spec K) (x : Y) (c : Spec R ⟶ Y)
    (k : K ⟶ R) (hc : c ≫ π = Spec.map k)
    (γ : R ⟶ Y.presheaf.stalk x) (hγ : Spec.map γ ≫ c = Y.fromSpecStalk x) :
    k ≫ γ = structureStalkMap π x := by
  apply Spec.map_injective
  rw [Spec.map_comp, specMap_structureStalkMap, ← hc, ← Category.assoc, hγ]

end QtSelection.Geometry
