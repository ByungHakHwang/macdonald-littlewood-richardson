import QtSelection.Geometry.Canonical.RelativeDeterminant
import QtSelection.Geometry.Canonical.ExteriorModuleLocalization
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Pullback maps for exterior differential sheaves

The sectionwise Kähler comparison along a scheme morphism is natural
in the target opens. Taking exterior powers and the adjoint of the
sheafified comparison gives the native pullback map.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable (K : Type u) [CommRing K] {X Y : Scheme.{u}}
  (j : Y ⟶ X) (f : X ⟶ Spec (CommRingCat.of K))

local notation "J" => (Opens.map j.base).op
local notation "jP" => PresheafOfModules.pushforward j.toRingCatSheafHom.hom
local notation "P" => relativeCotangentPresheaf K f
local notation "Q" => relativeCotangentPresheaf K (j ≫ f)
local notation:max "a" U:arg => (affineBaseSections K f).app U
local notation:max "b" V:arg => (affineBaseSections K (j ≫ f)).app V

/-- The absolute base action on a pulled-back open is the composite of
the original base action and the actual section ring map. -/
theorem affineBaseSections_comp_schemeApp (U : X.Opens) :
    b (op (j ⁻¹ᵁ U)) = a (op U) ≫ j.app U := by
  let r := (Scheme.ΓSpecIso (CommRingCat.of K)).inv
  change r ≫ (j ≫ f).appTop ≫ Y.presheaf.map (j ⁻¹ᵁ U).leTop.op =
    (r ≫ f.appTop ≫ X.presheaf.map U.leTop.op) ≫ j.app U
  simp only [Scheme.Hom.comp_appTop, Category.assoc]
  exact congrArg (fun s ↦ r ≫ f.appTop ≫ s) (j.naturality U.leTop.op).symm

private def relativeCotangentToInverseImageOpen (U : X.Opensᵒᵖ) :
    (P).obj U ⟶ ((jP).obj Q).obj U :=
  CommRingCat.KaehlerDifferential.map (g := 𝟙 (CommRingCat.of K)) (g' := j.app U.unop)
    ((Category.id_comp _).trans (affineBaseSections_comp_schemeApp K j f U.unop))

private theorem relativeCotangentToInverseImageOpen_d (U : X.Opensᵒᵖ) (x : X.presheaf.obj U) :
    relativeCotangentToInverseImageOpen K j f U
        (CommRingCat.KaehlerDifferential.d (f := a U) x) =
      (CommRingCat.KaehlerDifferential.d (f := b ((J).obj U)) (j.app U.unop x) :
        (Q).obj ((J).obj U)) :=
  CommRingCat.KaehlerDifferential.map_d (g := 𝟙 (CommRingCat.of K)) (g' := j.app U.unop)
    ((Category.id_comp _).trans (affineBaseSections_comp_schemeApp K j f U.unop)) x

/-- The natural map from the sectionwise differential presheaf to the
pushforward of sectionwise differentials on the source. -/
def relativeCotangentPresheafToPushforward : P ⟶ (jP).obj Q where
  app U := relativeCotangentToInverseImageOpen K j f U
  naturality {U V} h := by
    apply CommRingCat.KaehlerDifferential.ext
    intro x
    let hY := (J).map h
    let gU := relativeCotangentToInverseImageOpen K j f U
    let gV := relativeCotangentToInverseImageOpen K j f V
    change gV ((P).map h (CommRingCat.KaehlerDifferential.d (f := a U) x)) =
      (Q).map hY (gU (CommRingCat.KaehlerDifferential.d (f := a U) x))
    have hX := PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map_d
      (affineBaseSections K f) h x
    have hYd := PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map_d
      (affineBaseSections K (j ≫ f)) hY (j.app U.unop x)
    have hS : j.app V.unop (X.presheaf.map h x) = Y.presheaf.map hY (j.app U.unop x) :=
      congr($(j.naturality h) x)
    exact (congrArg (fun z : (P).obj V ↦ gV z) hX).trans <|
      (relativeCotangentToInverseImageOpen_d K j f V (X.presheaf.map h x)).trans <|
        (congrArg (CommRingCat.KaehlerDifferential.d (f := b ((J).obj V))) hS).trans <|
          hYd.symm.trans <| congrArg (fun z : (Q).obj ((J).obj U) ↦ (Q).map hY z)
            (relativeCotangentToInverseImageOpen_d K j f U x).symm

variable (n : ℕ)

local notation "EP" => relativeExteriorCotangentPresheaf K f n
local notation "EQ" => relativeExteriorCotangentPresheaf K (j ≫ f) n
local notation "LP" => relativeExteriorCotangentSheaf K f n
local notation "LQ" => relativeExteriorCotangentSheaf K (j ≫ f) n
local notation "d" => relativeCotangentPresheafToPushforward K j f
local notation "ηY" => (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app EQ

/-- The natural comparison of exterior differential presheaves on
a target open and its inverse image. -/
def relativeExteriorCotangentPresheafToPushforward : EP ⟶ (jP).obj EQ where
  app U := exteriorModuleRestrict (j.app U.unop) ((d).app U) n
  naturality {U V} h := by
    let hY := (J).map h
    apply ModuleCat.hom_ext
    apply exteriorPower.linearMap_ext (R := X.presheaf.obj U)
    apply AlternatingMap.ext
    intro v
    change exteriorModuleRestrict (j.app V.unop) ((d).app V) n
        (exteriorModuleRestrict (X.presheaf.map h) ((P).map h) n (ModuleCat.exteriorPower.mk v)) =
      exteriorModuleRestrict (Y.presheaf.map hY) ((Q).map hY) n
        (exteriorModuleRestrict (j.app U.unop) ((d).app U) n (ModuleCat.exteriorPower.mk v))
    rw [exteriorModuleRestrict_mk, exteriorModuleRestrict_mk, exteriorModuleRestrict_mk]
    exact (congrArg (ModuleCat.exteriorPower.mk (R := Y.presheaf.obj ((J).obj V))
      (M := (Q).obj ((J).obj V)))
      (funext fun t ↦ PresheafOfModules.naturality_apply (d) h (v t))).trans
      (exteriorModuleRestrict_mk (Y.presheaf.map hY) ((Q).map hY) n
        (fun i ↦ ((d).app U) (v i))).symm

/-- On an open with localized section rings, the canonical exterior
comparison is a localization of modules. -/
theorem relativeExteriorCotangentPresheafToPushforward_app_isLocalizedModule (U : X.Opens)
    (M : Submonoid Γ(X, U)) :
    letI : Algebra Γ(X, U) Γ(Y, j ⁻¹ᵁ U) := (j.app U).hom.toAlgebra
    IsLocalization M Γ(Y, j ⁻¹ᵁ U) →
      IsLocalizedModule M ((relativeExteriorCotangentPresheafToPushforward K j f n).app (op U)).hom := by
  let R := Γ(X, U)
  let T := Γ(Y, j ⁻¹ᵁ U)
  let _ : Algebra K R := (a (op U)).hom.toAlgebra
  let _ : Algebra K T := (b (op (j ⁻¹ᵁ U))).hom.toAlgebra
  let _ : Algebra R T := (j.app U).hom.toAlgebra
  intro hLoc
  let _ : IsLocalization M T := hLoc
  let _ : IsScalarTower K R T := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (affineBaseSections_comp_schemeApp K j f U))
  have hd : IsLocalizedModule M ((d).app (op U)).hom :=
    KaehlerDifferential.isLocalizedModule_map K R T M
  exact exteriorModuleRestrict_isLocalizedModule (j.app U) ((d).app (op U)) M n hLoc hd

private def relativeExteriorCotangentPresheafToSheafPushforward :
    EP ⟶ ((Scheme.Modules.pushforward j).obj LQ).val :=
  relativeExteriorCotangentPresheafToPushforward K j f n ≫ (jP).map ηY

/-- The actual pullback morphism for absolute exterior cotangent sheaves. -/
def relativeExteriorCotangentPullbackMap :
    (Scheme.Modules.pullback j).obj LP ⟶ LQ :=
  ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).symm
    ((PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm
      (relativeExteriorCotangentPresheafToSheafPushforward K j f n))

end QtSelection.Geometry.Canonical
