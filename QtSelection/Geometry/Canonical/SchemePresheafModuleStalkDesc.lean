import QtSelection.Geometry.Canonical.SchemeModuleNativeStalk
import Mathlib.Topology.Sheaves.Sheafify

/-!
# Descending semilinear section maps to the stalk of a module sheafification
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {X : Scheme.{u}} (P : X.PresheafOfModules) (x : X)

local notation "S" => X.presheaf.stalk x
local notation "F" =>
  (show X.Modules from (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P)
local notation "Pₐ" => (show TopCat.Presheaf Ab X from P.presheaf)
local notation "η" => (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P

private def schemePresheafModuleStalkUnitIso : (Pₐ).stalk x ≅ (F).presheaf.stalk x := by
  let g := CategoryTheory.toSheafify (Opens.grothendieckTopology X) (Pₐ)
  let _ := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x Ab (Pₐ)
  exact asIso ((TopCat.Presheaf.stalkFunctor Ab x).map g)

private theorem schemePresheafModuleStalkUnitIso_hom_germ (U : X.Opens) (hx : x ∈ U)
    (s : P.obj (op U)) :
    (schemePresheafModuleStalkUnitIso P x).hom ((Pₐ).germ U x hx s) =
      (F).presheaf.germ U x hx ((η).app (op U) s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (Pₐ)) s

/-- A stalk section of a sheafified module comes from the original presheaf
on a smaller neighborhood inside any specified neighborhood. -/
theorem schemePresheafModule_exists_le_unitGerm_eq (m : schemeModuleStalk (F) x)
    {V : X.Opens} (hV : x ∈ V) :
    ∃ U ≤ V, ∃ (hx : x ∈ U) (s : P.obj (op U)),
      (F).presheaf.germ U x hx ((η).app (op U) s) = m := by
  let e := schemePresheafModuleStalkUnitIso P x
  obtain ⟨U, hUV, hx, s, hs⟩ := (Pₐ).exists_le_germ_eq (e.inv m) hV
  refine ⟨U, hUV, hx, s, (schemePresheafModuleStalkUnitIso_hom_germ P x U hx s).symm.trans ?_⟩
  exact (congrArg e.hom hs).trans
    (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e.inv_hom_id) m)

variable {M : Type u} [AddCommGroup M] [Module (X.presheaf.stalk x) M]
  (l : ∀ (U : X.Opens) (hx : x ∈ U), P.obj (op U) →ₛₗ[(X.presheaf.germ U x hx).hom] M)
  (h : ∀ {U V : X.Opens} (i : U ⟶ V) (hx : x ∈ U) (s : P.obj (op V)),
    l U hx (P.map i.op s) = l V (i.le hx) s)

private def schemePresheafModuleStalkDescCocone :
    Cocone ((OpenNhds.inclusion x).op ⋙ P.presheaf) :=
  Cocone.mk (AddCommGrpCat.of M)
    { app := fun U ↦ AddCommGrpCat.ofHom (l U.unop.1 U.unop.2).toAddMonoidHom
      naturality := fun U V i ↦ by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro s
        exact h ((OpenNhds.inclusion x).map i.unop) V.unop.2 s }

private def schemePresheafModuleStalkDescAdd : schemeModuleStalk (F) x →+ M :=
  ((schemePresheafModuleStalkUnitIso P x).inv ≫
    colimit.desc _ (schemePresheafModuleStalkDescCocone P x l h)).hom

private theorem schemePresheafModuleStalkDescAdd_germ (U : X.Opens) (hx : x ∈ U)
    (s : P.obj (op U)) :
    schemePresheafModuleStalkDescAdd P x l h ((F).presheaf.germ U x hx ((η).app (op U) s)) =
      l U hx s := by
  let e := schemePresheafModuleStalkUnitIso P x
  let a := colimit.desc _ (schemePresheafModuleStalkDescCocone P x l h)
  change a (e.inv ((F).presheaf.germ U x hx ((η).app (op U) s))) = _
  have hu : e.hom ((Pₐ).germ U x hx s) = (F).presheaf.germ U x hx ((η).app (op U) s) :=
    schemePresheafModuleStalkUnitIso_hom_germ P x U hx s
  have he : e.inv (e.hom ((Pₐ).germ U x hx s)) = (Pₐ).germ U x hx s :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e.hom_inv_id) _
  calc
    _ = a (e.inv (e.hom ((Pₐ).germ U x hx s))) :=
      congrArg (fun t ↦ a (e.inv t)) hu.symm
    _ = a ((Pₐ).germ U x hx s) := congrArg a he
    _ = l U hx s := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (colimit.ι_desc (schemePresheafModuleStalkDescCocone P x l h) (op ⟨U, hx⟩))) s

/-- Compatible semilinear section maps induce a map linear over the scheme
stalk ring from the stalk of the sheafification. -/
def schemePresheafModuleStalkDesc : schemeModuleStalk (F) x →ₗ[S] M where
  __ := schemePresheafModuleStalkDescAdd P x l h
  map_smul' r m := by
    obtain ⟨V, hV, a, ha⟩ := X.presheaf.exists_germ_eq r
    obtain ⟨U, hUV, hx, s, hs⟩ := schemePresheafModule_exists_le_unitGerm_eq P x m hV
    let t := X.presheaf.map (homOfLE hUV).op a
    let L := schemePresheafModuleStalkDescAdd P x l h
    let u := (η).app (op U)
    have ht : X.presheaf.germ U x hx t = r :=
      (X.presheaf.germ_res_apply (homOfLE hUV) x hx a).trans ha
    have he : (F).presheaf.germ U x hx (u (t • s)) = r • m :=
      (congrArg ((F).presheaf.germ U x hx) (u.hom.map_smul t s)).trans <|
        (schemeModuleStalk_germ_smul (F) x U hx t (u s)).trans (congrArg₂ (· • ·) ht hs)
    calc
      L (r • m) = L ((F).presheaf.germ U x hx (u (t • s))) := congrArg L he.symm
      _ = l U hx (t • s) := schemePresheafModuleStalkDescAdd_germ P x l h U hx (t • s)
      _ = X.presheaf.germ U x hx t • l U hx s := (l U hx).map_smulₛₗ t s
      _ = r • L m := congrArg₂ (· • ·) ht <|
        (schemePresheafModuleStalkDescAdd_germ P x l h U hx s).symm.trans (congrArg L hs)

/-- The descended map takes the germ of a section under the sheafification
unit to its specified local value. -/
theorem schemePresheafModuleStalkDesc_germ (U : X.Opens) (hx : x ∈ U) (s : P.obj (op U)) :
    schemePresheafModuleStalkDesc P x l h ((F).presheaf.germ U x hx ((η).app (op U) s)) = l U hx s :=
  schemePresheafModuleStalkDescAdd_germ P x l h U hx s

end QtSelection.Geometry.Canonical
