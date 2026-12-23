import QtSelection.Geometry.Canonical.ExteriorOpenRestriction

/-!
# Native wedge generators for the exterior of an affine chart module
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u

/-- The section obtained from a wedge by exterior sheafification. -/
abbrev affineChartExteriorWedgeSection {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (n : ℕ) (v : Fin n → Γ(M, U)) : Γ(schemeModuleExterior M n, U) :=
  (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (exteriorPresheaf M.val n).presheaf).app (op U)
    (ModuleCat.exteriorPower.mk (R := Γ(X, U)) v)

set_option quotPrecheck false
set_option hygiene false
local notation "B" => A.exteriorPower n
set_option hygiene true

variable {X : Scheme.{u}} {R : CommRingCat.{u}}
  (j : Spec R ⟶ X) [IsOpenImmersion j] (M : X.Modules)
  (A : ModuleCat.{u} R) (e : M.restrict j ≅ tilde A) (n : ℕ)

/-- The actual exterior power of a scheme module restricts to
the associated exterior power of the affine coefficient module. -/
def schemeModuleExteriorAffineChartIso :
    (schemeModuleExterior M n).restrict j ≅ tilde B :=
  schemeModuleExteriorRestrictIso j M n ≪≫ schemeModuleExteriorCongrIso e n ≪≫
    schemeModuleExteriorTildeIso (R := R) A n

/-- A simple wedge of elements in the affine coefficient module corresponds
to the wedge of the actual sections they represent. -/
theorem schemeModuleExteriorAffineChartIso_inv_toOpen_mk (U : (Spec R).Opens) (v : Fin n → A) :
    (schemeModuleExteriorAffineChartIso j M A e n).inv.val.app (op U)
      (tilde.toOpen B U (ModuleCat.exteriorPower.mk v)) =
    affineChartExteriorWedgeSection M (j ''ᵁ U) n
      (fun i ↦ e.inv.val.app (op U) (tilde.toOpen A U (v i))) := by
  let e₁ := schemeModuleExteriorRestrictIso j M n
  let e₂ := schemeModuleExteriorCongrIso e n
  let e₃ := schemeModuleExteriorTildeIso (R := R) A n
  let w (i : Fin n) : Γ(tilde A, U) := tilde.toOpen A U (v i)
  let w₀ (i : Fin n) : Γ(M.restrict j, U) := e.inv.val.app (op U) (w i)
  let z : Γ(tilde B, U) := tilde.toOpen B U (ModuleCat.exteriorPower.mk v)
  have h₃ : e₃.inv.val.app (op U) z = affineChartExteriorWedgeSection (tilde A) U n w := by
    have h := schemeModuleExteriorTildeIso_hom_toSheafify_mk A n U v
    change e₃.hom.val.app (op U) (affineChartExteriorWedgeSection (tilde A) U n w) = z at h
    exact (congrArg (e₃.inv.val.app (op U)) h).symm.trans
      (congr($(e₃.hom_inv_id).val.app (op U) (affineChartExteriorWedgeSection (tilde A) U n w)))
  have h₂ : e₂.inv.val.app (op U) (affineChartExteriorWedgeSection (tilde A) U n w) =
      affineChartExteriorWedgeSection (M.restrict j) U n w₀ := by
    have h := schemeModuleExteriorCongrIso_hom_toSheafify_mk e n U w₀
    have hW : (fun i ↦ e.hom.val.app (op U) (w₀ i)) = w := by
      funext i
      exact congr($(e.inv_hom_id).val.app (op U) (w i))
    rw [hW] at h
    change e₂.hom.val.app (op U) (affineChartExteriorWedgeSection (M.restrict j) U n w₀) =
      affineChartExteriorWedgeSection (tilde A) U n w at h
    exact (congrArg (e₂.inv.val.app (op U)) h).symm.trans
      (congr($(e₂.hom_inv_id).val.app (op U) (affineChartExteriorWedgeSection (M.restrict j) U n w₀)))
  have h₁ := schemeModuleExteriorRestrictIso_inv_toSheafify_mk j M n U w₀
  change e₁.inv.val.app (op U) (e₂.inv.val.app (op U) (e₃.inv.val.app (op U) z)) = _
  exact (congrArg (fun x ↦ e₁.inv.val.app (op U) (e₂.inv.val.app (op U) x)) h₃).trans
    ((congrArg (e₁.inv.val.app (op U)) h₂).trans h₁)

end QtSelection.Geometry.Canonical
