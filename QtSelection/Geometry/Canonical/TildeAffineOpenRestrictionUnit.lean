import QtSelection.Geometry.Canonical.SchemeModulePullbackSectionRestriction
import QtSelection.Geometry.Canonical.TildeAffinePullbackAlgebraUnit

/-!
# Native generators under restriction to another affine spectrum
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped ChangeOfRings TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

set_option hygiene false
local notation "j" => Spec.map f
local notation "N" => (ModuleCat.extendScalars f.hom).obj M
local notation "U" => (j) ''ᵁ (⊤ : (Spec A).Opens)
set_option hygiene true

variable {R A : CommRingCat.{u}} (f : R ⟶ A) [IsOpenImmersion (Spec.map f)]
  (M : ModuleCat.{u} R)

/-- The actual restriction of an associated module to an affine open
is the associated coefficient extension. -/
def tildeAffineOpenRestrictionIso : (tilde M).restrict (j) ≅ tilde (N) :=
  (Scheme.Modules.restrictFunctorIsoPullback (j)).app (tilde M) ≪≫ tildePullbackAffineIso f M

/-- The native module generator on the affine open has the same numerator
and a unit coefficient in the actual scalar extension. -/
theorem tildeAffineOpenRestrictionIso_hom_top_toOpen (m : M) :
    (tildeAffineOpenRestrictionIso f M).hom.app ⊤ (tilde.toOpen («R» := R) M (U) m) =
      tilde.toOpen («R» := A) (N) ⊤ ((1 : A) ⊗ₜ[R,f.hom] m) := by
  let a := (Scheme.Modules.restrictFunctorIsoPullback (j)).app (tilde M)
  let u := tilde.toOpen («R» := R) M (U) m
  let z := tilde.toOpen («R» := R) M ⊤ m
  let W := (Scheme.Modules.pullback (j)).obj (tilde M)
  let y := schemeModulePullbackSectionHom (j) (tilde M) ⊤ z
  let hU : (U) ≤ (⊤ : (Spec R).Opens) := le_top
  let hV : (⊤ : (Spec A).Opens) ≤ (j) ⁻¹ᵁ (U) := ((j).preimage_image_eq ⊤).ge
  have hu : (tilde M).val.map (homOfLE hU).op z = u :=
    congr($(tilde.toOpen_res M ⊤ (U) (homOfLE hU)) m)
  have hY : schemeModulePullbackSectionOnLE (j) (tilde M) hV u = y := by
    have hp := schemeModulePullbackSectionOnLE_restrict (j) (tilde M) hU hV z
    rw [hu] at hp
    exact hp.trans (by
      change W.val.map (𝟙 _) y = y
      rw [W.val.map_id]
      rfl)
  have ha : a.inv.app ⊤ y = u := (congrArg (a.inv.app ⊤) hY).symm.trans
    (schemeModuleRestrictFunctorIsoPullback_inv_app_sectionOnLE (j) (tilde M) ⊤ u)
  have h' : a.hom.app ⊤ u = y :=
    (congrArg (a.hom.app ⊤) ha).symm.trans (congr($(a.inv_hom_id).app ⊤ y))
  change (tildePullbackAffineIso f M).hom.app ⊤ (a.hom.app ⊤ u) = _
  exact (congrArg ((tildePullbackAffineIso f M).hom.app ⊤) h').trans
    (tildePullbackAffineIso_hom_top_unit f M m)

end QtSelection.Geometry.Canonical
