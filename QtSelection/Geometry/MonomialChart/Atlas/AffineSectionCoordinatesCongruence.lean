import QtSelection.Geometry.Canonical.SchemeModuleEqualOpenCoordinates
import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyAffineRestriction

/-!
# Affine sections with a prescribed common scalar coordinate map
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical

universe u

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {T : Type u} [CommRing T]
  {q q' : Spec (CommRingCat.of T) ⟶ X} [IsOpenImmersion q] [IsOpenImmersion q']
  (V : X.Opens) (h : q.opensRange = V) (h' : q'.opensRange = V)

variable (M : X.Modules) (L : ModuleCat.{u} T)
  (e : M.val.obj (op q.opensRange) ≅ (ModuleCat.restrictScalars (affineSpecOpenCoordinateIso q).hom.hom).obj L)
  (τ : Γ(X, V) ≅ CommRingCat.of T)
  (hτ : τ = X.presheaf.mapIso (eqToIso h).op ≪≫ affineSpecOpenCoordinateIso q)

/-- The ambient scalar coordinate is unaffected by choosing an equal affine point. -/
theorem affineSpecOpenCoordinateIsoOnEqualOpen_congr_apply (hq : q = q') (x : Γ(X, V)) :
    (affineSpecOpenCoordinateIso q).hom (X.presheaf.map (eqToHom h).op x) =
      (affineSpecOpenCoordinateIso q').hom (X.presheaf.map (eqToHom h').op x) := by
  subst q'
  rfl

section Hom

variable (φ : Γ(X, V) →+* T)
  (hφ : ∀ x : Γ(X, V), φ x = (affineSpecOpenCoordinateIso q).hom (X.presheaf.map (eqToHom h).op x))

/-- A pointwise compatible scalar homomorphism can be used to read affine sections. -/
def affineModuleSectionCoordinatesAlongHom :
    M.val.obj (op V) ≅ (ModuleCat.restrictScalars φ).obj L := by
  have hEq : φ = (X.presheaf.mapIso (eqToIso h).op ≪≫ affineSpecOpenCoordinateIso q).hom.hom :=
    RingHom.ext hφ
  subst φ
  exact schemeModuleSectionIsoOnEqualOpen M h (affineSpecOpenCoordinateIso q) L e

/-- The resulting map acts by restriction along the equality of opens. -/
theorem affineModuleSectionCoordinatesAlongHom_apply (x : Γ(M, V)) :
    (affineModuleSectionCoordinatesAlongHom V h M L e φ hφ).hom x =
      e.hom (M.presheaf.map (eqToHom h).op x) := by
  have hEq : φ = (X.presheaf.mapIso (eqToIso h).op ≪≫ affineSpecOpenCoordinateIso q).hom.hom :=
    RingHom.ext hφ
  subst φ
  exact schemeModuleSectionIsoOnEqualOpen_hom_apply M h (affineSpecOpenCoordinateIso q) L e x

end Hom

end QtSelection.Geometry.MonomialChart.Atlas
