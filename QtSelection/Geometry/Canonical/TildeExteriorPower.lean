import QtSelection.Geometry.Canonical.AffineSheafificationEvaluation

/-!
# Exterior powers of associated module sheaves
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite PrimeSpectrum TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

/-- The exterior power of a scheme module, formed from the sectionwise
exterior power presheaf. -/
def schemeModuleExterior {X : Scheme.{u}} (M : X.Modules) (n : ℕ) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (exteriorPresheaf M.val n)

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R) (n : ℕ)

local notation "P" => exteriorPresheaf (tilde M).val n
local notation "F" => specPresheafInModuleCat (P)

private abbrev exteriorOpenRing (U : (Spec R).Opens) : R ⟶ Γ(Spec R, U) :=
  CommRingCat.ofHom (algebraMap R Γ(Spec R, U))

private def exteriorOpenMap (U : (Spec R).Opens) :
    M ⟶ (ModuleCat.restrictScalars (exteriorOpenRing U).hom).obj ((tilde M).val.obj (op U)) :=
  ModuleCat.ofHom (X := M) (Y := (ModuleCat.restrictScalars (exteriorOpenRing U).hom).obj
    ((tilde M).val.obj (op U))) (tilde.toOpen M U).hom

private def exteriorToOpen (U : (Spec R).Opens) : M.exteriorPower n ⟶ (F).obj (op U) :=
  ModuleCat.ofHom (X := M.exteriorPower n) (Y := (F).obj (op U))
    (exteriorModuleRestrict (exteriorOpenRing U) (exteriorOpenMap M U) n).hom

private abbrev sectionModule (U : (Spec R).Opens) : ModuleCat Γ(Spec R, U) :=
  (tilde M).val.obj (op U)

private theorem exteriorToOpen_mk (U : (Spec R).Opens) (v : Fin n → M) :
    exteriorToOpen M n U (ModuleCat.exteriorPower.mk v) =
      (show (F).obj (op U) from
        (ModuleCat.exteriorPower.mk (M := sectionModule M U)
          (fun i ↦ show sectionModule M U from tilde.toOpen M U (v i)) :
          (sectionModule M U).exteriorPower n)) :=
  exteriorModuleRestrict_mk _ _ _ _

private theorem exteriorToOpen_comp_restriction {U V : (Spec R).Opens} (i : V ⟶ U) :
    exteriorToOpen M n U ≫ (F).map i.op = exteriorToOpen M n V := by
  apply ModuleCat.hom_ext
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change (P).map i.op (exteriorToOpen M n U (ModuleCat.exteriorPower.mk v)) =
    exteriorToOpen M n V (ModuleCat.exteriorPower.mk v)
  rw [exteriorToOpen_mk, exteriorToOpen_mk]
  change exteriorModuleRestrict ((Spec R).presheaf.map i.op) ((tilde M).val.map i.op) n
    (ModuleCat.exteriorPower.mk (fun k ↦ tilde.toOpen M U (v k))) = _
  rw [exteriorModuleRestrict_mk]
  congr 1

private theorem exteriorToOpenTop_bijective :
    Function.Bijective (exteriorToOpen M n ⊤) := by
  apply exteriorModuleRestrict_bijective_of_ringIso (exteriorOpenRing ⊤) (exteriorOpenMap M ⊤)
  · exact (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm.bijective
  · exact ConcreteCategory.bijective_of_isIso (tilde.toOpen M ⊤)

private theorem exteriorToOpenBasic_isLocalizedModule (r : R) :
    IsLocalizedModule.Away r (exteriorToOpen M n (basicOpen r)).hom := by
  apply exteriorModuleRestrict_isLocalizedModule
  · let U : (Spec R).Opens := basicOpen r
    let T := Γ(Spec R, U)
    let a : Algebra R T := inferInstance
    have hA : (exteriorOpenRing U).hom.toAlgebra = a := toAlgebra_algebraMap
    exact Eq.mp (congrArg (fun A : Algebra R T ↦ @IsLocalization R _ (.powers r) T _ A) hA.symm)
      (inferInstanceAs (IsLocalization.Away r Γ(Spec R, basicOpen r)))
  · exact inferInstanceAs (IsLocalizedModule.Away r (tilde.toOpen M (basicOpen r)).hom)

private theorem exteriorPresheafBasicOpen_isLocalizedModule (r : R) :
    IsLocalizedModule.Away r (specPresheafBasicOpenRestriction (P) r) := by
  apply (IsLocalizedModule.comp_iff_of_bijective_right (Submonoid.powers r)
    (exteriorToOpen M n ⊤).hom (exteriorToOpenTop_bijective M n)).mp
  have h := congrArg ModuleCat.Hom.hom
    (exteriorToOpen_comp_restriction M n (homOfLE (le_top : basicOpen r ≤ ⊤)))
  change (specPresheafBasicOpenRestriction (P) r).comp (exteriorToOpen M n ⊤).hom =
    (exteriorToOpen M n (basicOpen r)).hom at h
  rw [h]
  exact exteriorToOpenBasic_isLocalizedModule M n r

/-- On an affine spectrum, sheaf exterior powers agree with exterior
powers of the original module. -/
def schemeModuleExteriorTildeIso :
    schemeModuleExterior (tilde M) n ≅ tilde (M.exteriorPower n) :=
  specPresheafSheafificationIsoTilde (P) (exteriorPresheafBasicOpen_isLocalizedModule M n) ≪≫
    (tilde.functor R).mapIso
      (LinearEquiv.ofBijective (exteriorToOpen M n ⊤).hom (exteriorToOpenTop_bijective M n)).symm.toModuleIso

/-- The affine exterior comparison sends the wedge of local representatives
of generators to the local representative of their original wedge. -/
theorem schemeModuleExteriorTildeIso_hom_toSheafify_mk (U : (Spec R).Opens) (v : Fin n → M) :
    (schemeModuleExteriorTildeIso M n).hom.val.app (op U)
      ((CategoryTheory.toSheafify (Opens.grothendieckTopology (Spec R)) (P).presheaf).app (op U)
        (ModuleCat.exteriorPower.mk (R := Γ(Spec R, U)) (M := (tilde M).val.obj (op U)) (n := n)
          (fun i ↦ show Γ(tilde M, U) from tilde.toOpen M U (v i)))) =
    tilde.toOpen (M.exteriorPower n) U (ModuleCat.exteriorPower.mk v) := by
  let e := LinearEquiv.ofBijective (exteriorToOpen M n ⊤).hom (exteriorToOpenTop_bijective M n)
  let p : M.exteriorPower n := ModuleCat.exteriorPower.mk v
  let g := (homOfLE (le_top : U ≤ ⊤)).op
  have hRes : (P).map g (e p) =
      ModuleCat.exteriorPower.mk (R := Γ(Spec R, U)) (M := (tilde M).val.obj (op U)) (n := n)
        (fun i ↦ show Γ(tilde M, U) from tilde.toOpen M U (v i)) := by
    have h := congr($(exteriorToOpen_comp_restriction M n g.unop) p)
    exact h.trans (exteriorToOpen_mk M n U v)
  let E := specPresheafSheafificationIsoTilde (P) (exteriorPresheafBasicOpen_isLocalizedModule M n)
  let β := (tilde.functor R).map e.symm.toModuleIso.hom
  change β.val.app (op U) (E.hom.val.app (op U) _) = _
  have hs := specPresheafSheafificationIsoTilde_open_restriction (P)
    (exteriorPresheafBasicOpen_isLocalizedModule M n) U (e p)
  change E.hom.val.app (op U)
    ((CategoryTheory.toSheafify (Opens.grothendieckTopology (Spec R)) (P).presheaf).app (op U)
      ((P).map g (e p))) = tilde.toOpen ((F).obj (op ⊤)) U (e p) at hs
  rw [← hRes, hs]
  have hβ := congr($(tilde.toOpen_map_app e.symm.toModuleIso.hom U) (e p))
  change β.val.app (op U) (tilde.toOpen ((F).obj (op ⊤)) U (e p)) =
    tilde.toOpen (M.exteriorPower n) U (e.symm (e p)) at hβ
  rw [hβ, LinearEquiv.symm_apply_apply]

end QtSelection.Geometry.Canonical
