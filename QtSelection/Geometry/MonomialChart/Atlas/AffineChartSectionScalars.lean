import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyAffine
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# The coefficient action on the restriction of a sheaf to an affine chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "A" => CommRingCat.of R
local notation "XA" => Spec (A)
local notation "V" => Scheme.Hom.opensRange j
set_option hygiene true

variable {X : Scheme.{u}} {R : Type u} [CommRing R]
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]

private theorem affineSpecRangePullback_top : (⊤ : (XA).Opens) ≤ j ⁻¹ᵁ (V) := by
  simp

/-- The affine-coordinate isomorphism is the actual section pullback followed
by the usual isomorphism of global sections of an affine spectrum. -/
theorem affineSpecOpenCoordinateIso_eq_appLE_top :
    j.appLE (V) (⊤ : (XA).Opens) (affineSpecRangePullback_top j) ≫ (Scheme.ΓSpecIso (A)).hom =
      (affineSpecOpenCoordinateIso j).hom := by
  let t := (isAffineOpen_top (XA)).fromSpec
  have ht : t = Spec.map (Scheme.ΓSpecIso (A)).inv := by
    apply (cancel_mono (XA).toSpecΓ).mp
    rw [SpecMap_ΓSpecIso_inv_toSpecΓ]
    change (isAffineOpen_top (XA)).fromSpec ≫ (XA).toSpecΓ = _
    rw [IsAffineOpen.fromSpec_top]
    exact (XA).isoSpec.inv_hom_id
  have hq := IsAffineOpen.SpecMap_appLE_fromSpec j (isAffineOpen_opensRange j)
    (isAffineOpen_top (XA)) (affineSpecRangePullback_top j)
  change _ = t ≫ j at hq
  apply Spec.map_injective
  rw [← cancel_mono (isAffineOpen_opensRange j).fromSpec, Spec.map_comp, Category.assoc, hq, ht,
      affineSpecOpenCoordinateIso_Spec_map, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
      Spec.map_id, Category.id_comp]

private theorem ΓIsoTop_inv_eq_appLE_top :
    (IsOpenImmersion.ΓIsoTop j).inv = j.appLE (V) (⊤ : (XA).Opens) (affineSpecRangePullback_top j) := by
  unfold IsOpenImmersion.ΓIsoTop
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.op_inv, eqToIso.inv,
    Scheme.Hom.appIso_hom']
  change X.presheaf.map (eqToHom j.image_top_eq_opensRange).op ≫ _ = _
  rw [Scheme.Hom.map_appLE]

/-- The scalar map to the ambient section ring is the inverse of the
affine chart coordinate isomorphism. -/
theorem affineSpecOpenCoordinateIso_inv_eq_ΓIsoTop :
    (affineSpecOpenCoordinateIso j).inv =
      (Scheme.ΓSpecIso (A)).inv ≫ (IsOpenImmersion.ΓIsoTop j).hom := by
  apply (cancel_mono ((IsOpenImmersion.ΓIsoTop j).inv ≫ (Scheme.ΓSpecIso (A)).hom)).mp
  rw [ΓIsoTop_inv_eq_appLE_top, affineSpecOpenCoordinateIso_eq_appLE_top, Iso.inv_hom_id,
    ← affineSpecOpenCoordinateIso_eq_appLE_top, ← ΓIsoTop_inv_eq_appLE_top]
  simp

variable (M : X.Modules)

private def affineModuleGlobalSectionsAbIso : Γ(M.restrict j, (⊤ : (XA).Opens)) ≅ Γ(M, V) :=
  M.restrictAppIso j ⊤ ≪≫ M.presheaf.mapIso (eqToIso j.image_top_eq_opensRange.symm).op

private abbrev ambientSections : ModuleCat.{u} R :=
  (ModuleCat.restrictScalars (affineSpecOpenCoordinateIso j).inv.hom).obj (M.val.obj (op (V)))

/-- Global sections of the actual restriction to an affine chart identify
with the ambient sections on its image as modules over the chart algebra. -/
def affineModuleGlobalSectionsIso : moduleSpecΓFunctor.obj (M.restrict j) ≅ ambientSections j M := by
  let e := affineModuleGlobalSectionsAbIso j M
  let L : ModuleCat R := moduleSpecΓFunctor.obj (M.restrict j)
  let N : ModuleCat R := ambientSections j M
  let e' : L ≃ₗ[R] N :=
    { toFun := fun x ↦ e.hom x
      invFun := fun x ↦ e.inv x
      left_inv := fun x ↦ Iso.hom_inv_id_apply e x
      right_inv := fun x ↦ Iso.inv_hom_id_apply e x
      map_add' := fun x y ↦ e.hom.hom.map_add x y
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply]
        let x' : Γ(M.restrict j, (⊤ : (XA).Opens)) := x
        let r' : Γ(XA, ⊤) := (Scheme.ΓSpecIso (A)).inv r
        let t := (eqToHom j.image_top_eq_opensRange.symm).op
        have hring : (X.presheaf.map t) ((j.appIso ⊤).inv r') =
            (affineSpecOpenCoordinateIso j).inv r := by
          have h := congrArg (fun q : (A) ⟶ Γ(X, V) ↦ q r)
            (affineSpecOpenCoordinateIso_inv_eq_ΓIsoTop j)
          exact h.symm
        change M.presheaf.map t ((M.restrictAppIso j ⊤).hom (r' • x')) =
          (affineSpecOpenCoordinateIso j).inv r •
            M.presheaf.map t ((M.restrictAppIso j ⊤).hom x')
        rw [Scheme.Modules.smul_restrictAppIso_hom_apply, Scheme.Modules.map_smul, hring] }
  exact e'.toModuleIso

@[simp]
theorem affineModuleGlobalSectionsIso_hom_apply (x : moduleSpecΓFunctor.obj (M.restrict j)) :
    (affineModuleGlobalSectionsIso j M).hom x = (affineModuleGlobalSectionsAbIso j M).hom x :=
  rfl

end QtSelection.Geometry.MonomialChart.Atlas
