import QtSelection.Geometry.MonomialChart.Atlas.AffineChartSectionScalars
import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyAffineRestriction

/-!
# Sections of a restricted sheaf on the image of a smaller affine chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u v

set_option quotPrecheck false
set_option hygiene false
local notation "A" => CommRingCat.of R
local notation "XA" => Spec (A)
local notation "a" => CommRingCat.ofHom (algebraMap R T)
local notation "U" => Scheme.Hom.opensRange j
local notation "V" => Scheme.Hom.opensRange k
set_option hygiene true

variable {X : Scheme.{u}} {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
  (k : Spec (CommRingCat.of T) ⟶ X) [IsOpenImmersion k]
  (h : k = Spec.algebraMap R T ≫ j)
  (D : (Spec (CommRingCat.of R)).Opens) (hD : k.opensRange = j ''ᵁ D)

include h in
private theorem chartSubopen_le : V ≤ U := affineSpecOpen_le_of_factor j k (a) h

private def chartImageTopHom : op (j ''ᵁ (⊤ : (XA).Opens)) ⟶ op (U) :=
  (eqToHom j.image_top_eq_opensRange.symm).op

private def chartImageOpenHom : op (j ''ᵁ D) ⟶ op (V) := (eqToHom hD).op

private def chartBasicOpenHom : op (⊤ : (XA).Opens) ⟶ op D := D.leTop.op

private def chartRestrictionHom : op (U) ⟶ op (V) := (homOfLE (chartSubopen_le j k h)).op

private theorem map_chartImageOpen {C : Type v} [Category C] (F : X.Opensᵒᵖ ⥤ C) :
    F.map (j.opensFunctor.op.map (chartBasicOpenHom D)) ≫ F.map (chartImageOpenHom j k D hD) =
      F.map (chartImageTopHom j) ≫ F.map (chartRestrictionHom j k h) := by
  rw [← F.map_comp, ← F.map_comp, Subsingleton.elim
    (j.opensFunctor.op.map (chartBasicOpenHom D) ≫ chartImageOpenHom j k D hD)
    (chartImageTopHom j ≫ chartRestrictionHom j k h)]

include h in
private theorem chartImageOpen_scalar :
    (Scheme.ΓSpecIso (A)).inv ≫ (XA).presheaf.map (chartBasicOpenHom D) ≫
      (j.appIso D).inv ≫ X.presheaf.map (chartImageOpenHom j k D hD) =
    (a) ≫ (affineSpecOpenCoordinateIso k).inv := by
  rw [← Category.assoc ((XA).presheaf.map (chartBasicOpenHom D)), j.appIso_inv_naturality]
  simp only [Category.assoc]
  rw [map_chartImageOpen j k h D hD]
  have hh : (j.appIso ⊤).inv ≫ X.presheaf.map (chartImageTopHom j) =
      (IsOpenImmersion.ΓIsoTop j).hom := rfl
  rw [← Category.assoc (j.appIso ⊤).inv, hh, ← Category.assoc (Scheme.ΓSpecIso (A)).inv,
    ← affineSpecOpenCoordinateIso_inv_eq_ΓIsoTop]
  rw [← cancel_mono (affineSpecOpenCoordinateIso k).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  unfold chartRestrictionHom
  rw [affineSpecOpenCoordinateIso_restrict j k (a) h]
  simp

variable (M : X.Modules)

private def chartImageSectionAbIso : Γ(M.restrict j, D) ≅ Γ(M, V) :=
  M.restrictAppIso j D ≪≫ M.presheaf.mapIso (eqToIso hD).op

private abbrev sectionAtSmallerChart : ModuleCat.{u} R :=
  (ModuleCat.restrictScalars ((affineSpecOpenCoordinateIso k).inv.hom.comp (algebraMap R T))).obj
    (M.val.obj (op (V)))

include h in
/-- Source-chart sections on the image of a smaller affine spectrum are the
actual sections on that ambient open, using the source coefficient action. -/
def affineModuleSectionsIsoOfFactor :
    (modulesSpecToSheaf.obj (M.restrict j)).obj.obj (op D) ≅ sectionAtSmallerChart (R := R) k M := by
  let e := chartImageSectionAbIso j k D hD M
  let L : ModuleCat R := (modulesSpecToSheaf.obj (M.restrict j)).obj.obj (op D)
  let P := sectionAtSmallerChart (R := R) k M
  let e' : L ≃ₗ[R] P :=
    { toFun := fun x ↦ e.hom x
      invFun := fun x ↦ e.inv x
      left_inv := fun x ↦ Iso.hom_inv_id_apply e x
      right_inv := fun x ↦ Iso.inv_hom_id_apply e x
      map_add' := fun x y ↦ e.hom.hom.map_add x y
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply]
        let x' : Γ(M.restrict j, D) := x
        let r' : Γ(XA, D) := (XA).presheaf.map (chartBasicOpenHom D) ((Scheme.ΓSpecIso (A)).inv r)
        let i := chartImageOpenHom j k D hD
        have hr : X.presheaf.map i ((j.appIso D).inv r') =
            (affineSpecOpenCoordinateIso k).inv (algebraMap R T r) :=
          congrArg (fun q : (A) ⟶ Γ(X, V) ↦ q r) (chartImageOpen_scalar j k h D hD)
        change M.presheaf.map i ((M.restrictAppIso j D).hom (r' • x')) =
          (affineSpecOpenCoordinateIso k).inv (algebraMap R T r) •
            M.presheaf.map i ((M.restrictAppIso j D).hom x')
        rw [Scheme.Modules.smul_restrictAppIso_hom_apply]
        let y : Γ(M, V) := M.presheaf.map i ((M.restrictAppIso j D).hom x')
        exact (M.val.map_smul i _ _).trans (congrArg (fun c : Γ(X, V) ↦ c • y) hr) }
  exact e'.toModuleIso

/-- The coefficient-linear comparisons on the two opens intertwine the
actual restriction of sections. -/
theorem affineModuleSectionsIsoOfFactor_restrict (x : moduleSpecΓFunctor.obj (M.restrict j)) :
    (affineModuleSectionsIsoOfFactor j k h D hD M).hom
      ((modulesSpecToSheaf.obj (M.restrict j)).obj.map (chartBasicOpenHom D) x) =
    M.presheaf.map (chartRestrictionHom j k h) ((affineModuleGlobalSectionsIso j M).hom x) := by
  let i := chartBasicOpenHom D
  let r := M.restrictAppIso j ⊤
  let e := M.restrictAppIso j D
  let eTop := M.presheaf.map (chartImageTopHom j)
  let eD := M.presheaf.map (chartImageOpenHom j k D hD)
  have hs := M.map_restrictAppIso_hom j i
  have hc := map_chartImageOpen j k h D hD M.presheaf
  change eD (e.hom ((M.restrict j).presheaf.map i x)) =
    M.presheaf.map (chartRestrictionHom j k h) (eTop (r.hom x))
  have hx := congrArg (fun q ↦ q x) (congrArg (fun q ↦ q ≫ eD) hs)
  change eD (e.hom ((M.restrict j).presheaf.map i x)) = _ at hx
  rw [hx]
  have he := congrArg (fun q ↦ q (r.hom x)) hc
  exact he

end QtSelection.Geometry.MonomialChart.Atlas
