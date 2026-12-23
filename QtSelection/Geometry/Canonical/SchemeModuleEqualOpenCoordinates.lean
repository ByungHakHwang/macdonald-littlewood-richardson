import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Transporting section coordinates along an equality of opens
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} (Q : X.Modules) {U V : X.Opens} (h : U = V)
  {T : CommRingCat.{u}} (s : Γ(X, U) ≅ T) (L : ModuleCat.{u} T)
  (e : Q.val.obj (op U) ≅ (ModuleCat.restrictScalars s.hom.hom).obj L)

local notation "σ" => (X.presheaf.mapIso (eqToIso h).op ≪≫ s).hom.hom

/-- A section-coordinate isomorphism over one open induces the same
coordinates over an equal open, with the transported scalar map. -/
def schemeModuleSectionIsoOnEqualOpen :
    Q.val.obj (op V) ≅ (ModuleCat.restrictScalars (σ)).obj L := by
  let f := (X.presheaf.map (eqToHom h).op).hom
  let g := s.hom.hom
  let t : Q.val.obj (op V) ⟶ (ModuleCat.restrictScalars f).obj (Q.val.obj (op U)) :=
    Q.val.map (eqToHom h).op
  let : IsIso t := (ConcreteCategory.isIso_iff_bijective t).mpr
    (ConcreteCategory.bijective_of_isIso (Q.presheaf.mapIso (eqToIso h).op).hom)
  exact asIso t ≪≫ (ModuleCat.restrictScalars f).mapIso e ≪≫
    (ModuleCat.restrictScalarsComp'App f g (σ) rfl L).symm

/-- The transported isomorphism first restricts along the equality of opens. -/
@[simp]
theorem schemeModuleSectionIsoOnEqualOpen_hom_apply (z : Γ(Q, V)) :
    (schemeModuleSectionIsoOnEqualOpen Q h s L e).hom z =
      e.hom (Q.presheaf.map (eqToHom h).op z) := rfl

/-- The inverse returns a section of the second open using the inverse
transport of the original section. -/
@[simp]
theorem schemeModuleSectionIsoOnEqualOpen_inv_apply (z : L) :
    (schemeModuleSectionIsoOnEqualOpen Q h s L e).inv z =
      Q.presheaf.map (eqToHom h.symm).op (e.inv z) := by
  let m := schemeModuleSectionIsoOnEqualOpen Q h s L e
  apply (ConcreteCategory.bijective_of_isIso m.hom).injective
  change m.hom (m.inv z) = (schemeModuleSectionIsoOnEqualOpen Q h s L e).hom
    (Q.presheaf.map (eqToHom h.symm).op (e.inv z))
  rw [m.inv_hom_id_apply, schemeModuleSectionIsoOnEqualOpen_hom_apply]
  have ht := (Q.presheaf.mapIso (eqToIso h).op).inv_hom_id_apply (e.inv z)
  change Q.presheaf.map (eqToHom h).op (Q.presheaf.map (eqToHom h.symm).op (e.inv z)) = e.inv z at ht
  rw [ht, e.inv_hom_id_apply]

end QtSelection.Geometry.Canonical
