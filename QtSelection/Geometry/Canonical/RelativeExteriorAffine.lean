import QtSelection.Geometry.Canonical.RelativeCotangentRestriction
import QtSelection.Geometry.Canonical.RelativeDeterminant
import QtSelection.Geometry.Canonical.ExteriorModuleLocalization

/-!
# Affine comparison for exterior powers of relative cotangent sheaves
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

section Restriction

set_option quotPrecheck false
set_option hygiene false
local notation "P" => relativeCotangentPresheaf S (i ≫ f)
local notation "Q" => relativeCotangentPresheaf S f
set_option hygiene true

variable (S : Type u) [CommRing S] {X Y : Scheme.{u}}
  (i : X ⟶ Y) [IsOpenImmersion i] (f : Y ⟶ Spec (CommRingCat.of S)) (n : ℕ)

set_option backward.isDefEq.respectTransparency false in
/-- Compare sectionwise exterior powers with restriction along an open immersion. -/
def relativeExteriorCotangentPresheafRestrictHom :
    relativeExteriorCotangentPresheaf S (i ≫ f) n ⟶
      (schemePresheafRestrict i).obj (relativeExteriorCotangentPresheaf S f n) where
  app U := exteriorModuleRestrict (i.appIso U.unop).inv
    ((relativeCotangentPresheafRestrictIso S i f).hom.app U) n
  naturality {U V} h := by
    let e := (relativeCotangentPresheafRestrictIso S i f).hom
    let hY := i.opensFunctor.op.map h
    apply ModuleCat.hom_ext
    apply exteriorPower.linearMap_ext (R := X.presheaf.obj U)
    apply AlternatingMap.ext
    intro v
    change exteriorModuleRestrict (i.appIso V.unop).inv (e.app V) n
        (exteriorModuleRestrict (X.presheaf.map h) ((P).map h) n (ModuleCat.exteriorPower.mk v)) =
      exteriorModuleRestrict (Y.presheaf.map hY) ((Q).map hY) n
        (exteriorModuleRestrict (i.appIso U.unop).inv (e.app U) n (ModuleCat.exteriorPower.mk v))
    rw [exteriorModuleRestrict_mk, exteriorModuleRestrict_mk, exteriorModuleRestrict_mk]
    have hRight := exteriorModuleRestrict_mk (Y.presheaf.map hY) ((Q).map hY) n
      (fun t ↦ show (Q).obj (i.opensFunctor.op.obj U) from e.app U (v t))
    refine Eq.trans ?_ hRight.symm
    congr 1
    funext t
    exact PresheafOfModules.naturality_apply e h (v t)

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem relativeExteriorCotangentPresheafRestrictHom_app_mk (U : X.Opens)
    (v : Fin n → (P).obj (op U)) :
    (relativeExteriorCotangentPresheafRestrictHom S i f n).app (op U)
        (ModuleCat.exteriorPower.mk (R := Γ(X, U)) v) =
      (ModuleCat.exteriorPower.mk (R := Γ(Y, i ''ᵁ U))
        (fun t ↦ (relativeCotangentPresheafRestrictIso S i f).hom.app (op U) (v t)) :
        (ModuleCat.exteriorPower (R := Γ(Y, i ''ᵁ U)) ((Q).obj (op (i ''ᵁ U))) n)) :=
  exteriorModuleRestrict_mk _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Sectionwise exterior powers commute with restriction along an open immersion. -/
def relativeExteriorCotangentPresheafRestrictIso :
    relativeExteriorCotangentPresheaf S (i ≫ f) n ≅
      (schemePresheafRestrict i).obj (relativeExteriorCotangentPresheaf S f n) := by
  let g := relativeExteriorCotangentPresheafRestrictHom S i f n
  let e := relativeCotangentPresheafRestrictIso S i f
  have h (U : X.Opensᵒᵖ) : Function.Bijective (g.app U).hom := by
    let eU : (P).obj U ≅ ((schemePresheafRestrict i).obj Q).obj U :=
      ⟨e.hom.app U, e.inv.app U,
        congrArg (fun k ↦ PresheafOfModules.Hom.app k U) e.hom_inv_id,
        congrArg (fun k ↦ PresheafOfModules.Hom.app k U) e.inv_hom_id⟩
    exact exteriorModuleRestrict_bijective_of_ringIso (i.appIso U.unop).inv (e.hom.app U) n
      (ConcreteCategory.bijective_of_isIso (i.appIso U.unop).inv) eU.toLinearEquiv.bijective
  refine PresheafOfModules.isoMk (fun U ↦ (LinearEquiv.ofBijective (g.app U).hom (h U)).toModuleIso) ?_
  intro U V hUV
  exact g.naturality hUV

@[simp]
theorem relativeExteriorCotangentPresheafRestrictIso_hom :
    (relativeExteriorCotangentPresheafRestrictIso S i f n).hom =
      relativeExteriorCotangentPresheafRestrictHom S i f n := rfl

/-- The exterior cotangent sheaf of an open subscheme is the restricted exterior cotangent sheaf. -/
def relativeExteriorCotangentSheafRestrictIso :
    relativeExteriorCotangentSheaf S (i ≫ f) n ≅
      (relativeExteriorCotangentSheaf S f n).restrict i :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
      (relativeExteriorCotangentPresheafRestrictIso S i f n) ≪≫
    schemePresheafRestrictSheafificationIso i (relativeExteriorCotangentPresheaf S f n)

end Restriction

set_option backward.isDefEq.respectTransparency false in
/-- Exterior differential sections on a basic open are obtained by localizing
the exterior differential sections of the affine open. -/
theorem relativeExteriorCotangentPresheaf_isLocalizedModule_basicOpen
    (S : Type u) [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S))
    (n : ℕ) {U : X.Opens} (hU : IsAffineOpen U) (r : Γ(X, U)) :
    IsLocalizedModule.Away r
      ((relativeExteriorCotangentPresheaf S f n).map (homOfLE (X.basicOpen_le r)).op).hom := by
  let j : op U ⟶ op (X.basicOpen r) := (homOfLE (X.basicOpen_le r)).op
  exact exteriorModuleRestrict_isLocalizedModule (X.presheaf.map j)
    ((relativeCotangentPresheaf S f).map j) (.powers r) n (hU.isLocalization_basicOpen r)
    (relativeCotangentPresheaf_isLocalizedModule_basicOpen S f hU r)

set_option backward.isDefEq.respectTransparency false in
private theorem isLocalizedModule_specPresheaf_of_sections {A : CommRingCat.{u}}
    (F : (Spec A).PresheafOfModules) (r : A)
    (h : IsLocalizedModule.Away ((Scheme.ΓSpecIso A).inv r)
      (F.map (homOfLE ((Spec A).basicOpen_le ((Scheme.ΓSpecIso A).inv r))).op).hom) :
    IsLocalizedModule.Away r (specPresheafBasicOpenRestriction F r) := by
  suffices H : ∀ (U : (Spec A).Opens), U = (Spec A).basicOpen ((Scheme.ΓSpecIso A).inv r) →
      IsLocalizedModule.Away r ((specPresheafInModuleCat F).map
        (homOfLE (le_top : U ≤ ⊤)).op).hom by
    exact H (PrimeSpectrum.basicOpen r) (basicOpen_eq_of_affine r).symm
  intro U e
  subst U
  let B := Γ(Spec A, ⊤)
  let a : B := (Scheme.ΓSpecIso A).inv r
  let U := (Spec A).basicOpen a
  let j : op (⊤ : (Spec A).Opens) ⟶ op U := (homOfLE ((Spec A).basicOpen_le a)).op
  let M : ModuleCat B := F.obj (op ⊤)
  let N : ModuleCat B :=
    (ModuleCat.restrictScalars ((Spec A).ringCatSheaf.obj.map j).hom).obj (F.obj (op U))
  let g : M →ₗ[B] N := (F.map j).hom
  let t := (Scheme.ΓSpecIso A).inv.hom
  let : Algebra A B := t.toAlgebra
  let : Module A M := Module.compHom M t
  let : Module A N := Module.compHom N t
  let : IsScalarTower A B M := IsScalarTower.of_compHom A B M
  let : IsScalarTower A B N := IsScalarTower.of_compHom A B N
  let : IsLocalizedModule.Away (algebraMap A B r) g := h
  exact IsLocalizedModule.restrictScalars_powers (A := B) r g

section Affine

variable (S : Type u) [CommRing S] (A : CommRingCat.{u}) [Algebra S A] (n : ℕ)

local notation "XA" => (Spec A)
local notation "fSA" => Spec.algebraMap S A
local notation "P" => relativeCotangentPresheaf S fSA
local notation "E" => relativeExteriorCotangentPresheaf S fSA n

set_option backward.isDefEq.respectTransparency false in
private theorem specTop_algebraMap :
    CommRingCat.ofHom (algebraMap A Γ(XA, ⊤)) = (Scheme.ΓSpecIso A).inv := by
  rw [IsAffineOpen.algebraMap_Spec_obj (R := A) (U := ⊤)]
  change (Scheme.ΓSpecIso A).inv ≫ (XA).presheaf.map
    (homOfLE (le_top : (⊤ : (XA).Opens) ≤ ⊤)).op = _
  rw [show (homOfLE (le_top : (⊤ : (XA).Opens) ≤ ⊤)).op = 𝟙 _ from Subsingleton.elim _ _,
    (XA).presheaf.map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private def exteriorSpecTopScalarIso :
    (ModuleCat.restrictScalars (algebraMap A Γ(XA, ⊤))).obj ((E).obj (op ⊤)) ≅
      (specPresheafInModuleCat E).obj (op ⊤) := by
  let t : A →+* Γ(XA, ⊤) := (Scheme.ΓSpecIso A).inv.hom
  let s : Γ(XA, ⊤) →+* Γ(XA, ⊤) :=
    ((XA).presheaf.map (homOfLE (le_top : (⊤ : (XA).Opens) ≤ ⊤)).op).hom
  have h : algebraMap A Γ(XA, ⊤) = s.comp t := IsAffineOpen.algebraMap_Spec_obj
  exact ModuleCat.restrictScalarsComp'App t s _ h ((E).obj (op ⊤))

set_option backward.isDefEq.respectTransparency false in
/-- The exterior cotangent presheaf has the localization property on an affine spectrum. -/
theorem relativeExteriorCotangentSpec_isLocalizedModule (r : A) :
    IsLocalizedModule.Away r (specPresheafBasicOpenRestriction E r) :=
  isLocalizedModule_specPresheaf_of_sections E r
    (relativeExteriorCotangentPresheaf_isLocalizedModule_basicOpen S fSA n
      (isAffineOpen_top (XA)) ((Scheme.ΓSpecIso A).inv r))

set_option backward.isDefEq.respectTransparency false in
/-- The affine exterior cotangent section module is the exterior power of the
native algebraic Kähler module. -/
def relativeExteriorCotangentSpecModuleIso :
    ModuleCat.of A (⋀[A]^n (KaehlerDifferential S A)) ≅ (specPresheafInModuleCat E).obj (op ⊤) := by
  let a : A ⟶ Γ(XA, ⊤) := CommRingCat.ofHom (algebraMap A Γ(XA, ⊤))
  let g := relativeCotangentSpecToOpen S A ⊤
  let h := exteriorModuleRestrict a g n
  have ha : Function.Bijective a.hom := by
    change Function.Bijective (CommRingCat.ofHom (algebraMap A Γ(XA, ⊤))).hom
    rw [specTop_algebraMap A]
    exact ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv
  have hh : Function.Bijective h.hom := exteriorModuleRestrict_bijective_of_ringIso a g n ha
    (relativeCotangentSpecToOpen_bijective_top S A)
  have hM : CommRingCat.KaehlerDifferential (CommRingCat.ofHom (algebraMap S A)) =
      ModuleCat.of A (KaehlerDifferential S A) := by
    let K (a : Algebra S A) : ModuleCat A :=
      letI := a
      ModuleCat.of A (KaehlerDifferential S A)
    change K (algebraMap S A).toAlgebra = K inferInstance
    exact congrArg K toAlgebra_algebraMap
  exact eqToIso (congrArg (fun M : ModuleCat A ↦ M.exteriorPower n) hM.symm) ≪≫
    (LinearEquiv.ofBijective h.hom hh).toModuleIso ≪≫ exteriorSpecTopScalarIso S A n

/-- The exterior cotangent sheaf on an affine spectrum is the sheaf associated
to the exterior power of its Kähler differential module. -/
def relativeExteriorCotangentSpecIsoTilde :
    relativeExteriorCotangentSheaf S fSA n ≅ tilde (ModuleCat.of A (⋀[A]^n (KaehlerDifferential S A))) :=
  specPresheafSheafificationIsoTilde E (relativeExteriorCotangentSpec_isLocalizedModule S A n) ≪≫
    (tilde.functor A).mapIso (relativeExteriorCotangentSpecModuleIso S A n).symm

end Affine

/-- On an affine chart of a scheme, the exterior cotangent sheaf is associated
to the corresponding exterior power over the coordinate algebra. -/
def relativeExteriorCotangentChartIsoTilde (S : Type u) [CommRing S] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of S)) (A : CommRingCat.{u}) [Algebra S A]
    (j : Spec A ⟶ Y) [IsOpenImmersion j]
    (hj : j ≫ f = Spec.algebraMap S A) (n : ℕ) :
    (relativeExteriorCotangentSheaf S f n).restrict j ≅
      tilde (ModuleCat.of A (⋀[A]^n (KaehlerDifferential S A))) :=
  (relativeExteriorCotangentSheafRestrictIso S j f n).symm ≪≫
    eqToIso (congrArg (fun g ↦ relativeExteriorCotangentSheaf S (X := Spec A) g n) hj) ≪≫
    relativeExteriorCotangentSpecIsoTilde S A n

end QtSelection.Geometry.Canonical
