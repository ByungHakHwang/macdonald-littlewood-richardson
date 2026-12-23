import QtSelection.Geometry.Canonical.RelativeCotangent
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Pullback from an affine base by sectionwise scalar extension
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped ChangeOfRings TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of R))

/-- The coefficient ring acts on sections through the structure morphism. -/
abbrev affineBaseSectionRingHom (U : X.Opensᵒᵖ) : R →+* X.presheaf.obj U :=
  ((affineBaseSections R f).app U).hom

local notation "a" => affineBaseSectionRingHom f

private theorem affineBaseSectionRingHom_comp {U V : X.Opensᵒᵖ} (i : U ⟶ V) :
    a V = (X.presheaf.map i).hom.comp (a U) := by
  have h := (affineBaseSections R f).naturality i
  rw [Functor.const_obj_map] at h
  exact congrArg CommRingCat.Hom.hom ((Category.id_comp _).symm.trans h)

variable (M : ModuleCat.{u} R)

local notation "T[" U "]" => (ModuleCat.extendScalars (a U)).obj M

private def affineBaseTensorPresheafMap {U V : X.Opensᵒᵖ} (i : U ⟶ V) :
    T[U] ⟶ (ModuleCat.restrictScalars (X.presheaf.map i).hom).obj (T[V]) :=
  ((ModuleCat.extendRestrictScalarsAdj (a U)).homEquiv _ _).symm
    ((ModuleCat.extendRestrictScalarsAdj (a V)).unit.app M ≫
      (ModuleCat.restrictScalarsComp'App (a U) (X.presheaf.map i).hom (a V)
        (affineBaseSectionRingHom_comp f i) (T[V])).hom)

@[simp]
private theorem affineBaseTensorPresheafMap_one_tmul {U V : X.Opensᵒᵖ}
    (i : U ⟶ V) (m : M) :
    affineBaseTensorPresheafMap f M i ((1 : X.presheaf.obj U) ⊗ₜ[R,a U] m) =
      (1 : X.presheaf.obj V) ⊗ₜ[R,a V] m := by
  let e := (ModuleCat.extendRestrictScalarsAdj (a U)).homEquiv M
    ((ModuleCat.restrictScalars (X.presheaf.map i).hom).obj (T[V]))
  change e (e.symm _) m = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The presheaf of sectionwise scalar extensions from the affine base. -/
def affineBaseTensorPresheaf : X.PresheafOfModules where
  obj := fun U ↦ T[U]
  map := fun i ↦ affineBaseTensorPresheafMap f M i
  map_id U := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    rw [affineBaseTensorPresheafMap_one_tmul]
    rfl
  map_comp i j := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    rw [affineBaseTensorPresheafMap_one_tmul]
    change _ = affineBaseTensorPresheafMap f M j
      (affineBaseTensorPresheafMap f M i ((1 : X.presheaf.obj _) ⊗ₜ[R,a _] m))
    rw [affineBaseTensorPresheafMap_one_tmul, affineBaseTensorPresheafMap_one_tmul]

/-- Restrictions act on the section-ring coordinate of a pure tensor. -/
@[simp]
theorem affineBaseTensorPresheaf_map_tmul {U V : X.Opensᵒᵖ}
    (i : U ⟶ V) (r : X.presheaf.obj U) (m : M) :
    (affineBaseTensorPresheaf f M).map i (r ⊗ₜ[R,a U] m) =
      (X.presheaf.map i r) ⊗ₜ[R,a V] m := by
  change affineBaseTensorPresheafMap f M i (r ⊗ₜ[R,a U] m) = _
  rw [show (r ⊗ₜ[R,a U] m : T[U]) = r • ((1 : X.presheaf.obj U) ⊗ₜ[R,a U] m) by
    rw [ModuleCat.ExtendScalars.smul_tmul, mul_one]]
  rw [map_smul, affineBaseTensorPresheafMap_one_tmul]
  change X.presheaf.map i r • ((1 : X.presheaf.obj V) ⊗ₜ[R,a V] m : T[V]) = _
  rw [ModuleCat.ExtendScalars.smul_tmul, mul_one]

private def affineBaseTensorPresheafHom {M N : ModuleCat.{u} R} (k : M ⟶ N) :
    affineBaseTensorPresheaf f M ⟶ affineBaseTensorPresheaf f N where
  app U := (ModuleCat.extendScalars (a U)).map k
  naturality {U V} i := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    change (ModuleCat.extendScalars (a V)).map k
        ((affineBaseTensorPresheaf f M).map i ((1 : X.presheaf.obj U) ⊗ₜ[R,a U] m)) =
      (affineBaseTensorPresheaf f N).map i
        ((ModuleCat.extendScalars (a U)).map k ((1 : X.presheaf.obj U) ⊗ₜ[R,a U] m))
    rw [affineBaseTensorPresheaf_map_tmul, map_one]
    change ((1 : X.presheaf.obj V) ⊗ₜ[R,a V] (k m)) =
      (affineBaseTensorPresheaf f N).map i ((1 : X.presheaf.obj U) ⊗ₜ[R,a U] (k m))
    rw [affineBaseTensorPresheaf_map_tmul, map_one]

/-- Sectionwise scalar extension from the affine coefficient ring is functorial. -/
def affineBaseTensorPresheafFunctor : ModuleCat.{u} R ⥤ X.PresheafOfModules where
  obj M := affineBaseTensorPresheaf f M
  map k := affineBaseTensorPresheafHom f k
  map_id M := by
    ext U : 1
    exact (ModuleCat.extendScalars (a U)).map_id M
  map_comp k l := by
    ext U : 1
    exact (ModuleCat.extendScalars (a U)).map_comp k l

private abbrev baseRestrictedSection (P : X.PresheafOfModules) (U : X.Opensᵒᵖ) :=
  (ModuleCat.restrictScalars (a U)).obj (P.obj U)

private def baseRestrictedSectionMap (P : X.PresheafOfModules)
    {U V : X.Opensᵒᵖ} (i : U ⟶ V) :
    baseRestrictedSection f P U ⟶ baseRestrictedSection f P V :=
  (ModuleCat.restrictScalars (a U)).map (P.map i) ≫
    (ModuleCat.restrictScalarsComp'App (a U) (X.presheaf.map i).hom (a V)
      (affineBaseSectionRingHom_comp f i) (P.obj V)).inv

private abbrev topRestriction (U : X.Opensᵒᵖ) : op (⊤ : X.Opens) ⟶ U :=
  U.unop.leTop.op

/-- Global sections of a presheaf, with scalar action from the affine base. -/
def affineBasePresheafΓ : X.PresheafOfModules ⥤ ModuleCat.{u} R :=
  PresheafOfModules.evaluation X.ringCatSheaf.obj (op ⊤) ⋙ ModuleCat.restrictScalars (a (op ⊤))

private def affineBaseTensorLift (P : X.PresheafOfModules)
    (k : M ⟶ (affineBasePresheafΓ f).obj P) (U : X.Opensᵒᵖ) :
    (affineBaseTensorPresheaf f M).obj U ⟶ P.obj U :=
  ((ModuleCat.extendRestrictScalarsAdj (a U)).homEquiv _ _).symm
    (k ≫ baseRestrictedSectionMap f P (topRestriction U))

private theorem affineBaseTensorLift_one_tmul (P : X.PresheafOfModules)
    (k : M ⟶ (affineBasePresheafΓ f).obj P) (U : X.Opensᵒᵖ) (m : M) :
    affineBaseTensorLift f M P k U ((1 : X.presheaf.obj U) ⊗ₜ[R,a U] m) =
      P.map (topRestriction U) (k m) := by
  let e := (ModuleCat.extendRestrictScalarsAdj (a U)).homEquiv M (P.obj U)
  change e (e.symm _) m = _
  rw [Equiv.apply_symm_apply]
  rfl

private def affineBaseTensorDesc (P : X.PresheafOfModules)
    (k : M ⟶ (affineBasePresheafΓ f).obj P) : affineBaseTensorPresheaf f M ⟶ P where
  app := affineBaseTensorLift f M P k
  naturality {U V} i := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    change affineBaseTensorLift f M P k V
        ((affineBaseTensorPresheaf f M).map i ((1 : X.presheaf.obj U) ⊗ₜ[R,a U] m)) =
      P.map i (affineBaseTensorLift f M P k U ((1 : X.presheaf.obj U) ⊗ₜ[R,a U] m))
    rw [affineBaseTensorPresheaf_map_tmul, map_one, affineBaseTensorLift_one_tmul,
      affineBaseTensorLift_one_tmul, ← P.map_comp_apply]
    rfl

/-- A morphism from the tensor presheaf is determined by the global
sections assigned to its coefficient-module generators. -/
def affineBaseTensorPresheafHomEquiv (P : X.PresheafOfModules) :
    (affineBaseTensorPresheaf f M ⟶ P) ≃ (M ⟶ (affineBasePresheafΓ f).obj P) where
  toFun k := (ModuleCat.extendRestrictScalarsAdj (a (op ⊤))).homEquiv _ _ (k.app (op ⊤))
  invFun := affineBaseTensorDesc f M P
  left_inv k := by
    ext U : 1
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    change affineBaseTensorLift f M P _ U ((1 : X.presheaf.obj U) ⊗ₜ[R,a U] m) = _
    rw [affineBaseTensorLift_one_tmul]
    change P.map (topRestriction U) (k.app (op ⊤) ((1 : X.presheaf.obj (op ⊤)) ⊗ₜ[R,a (op ⊤)] m)) = _
    rw [← PresheafOfModules.naturality_apply k (topRestriction U)]
    rw [affineBaseTensorPresheaf_map_tmul, map_one]
    rfl
  right_inv k := by
    ext m
    change affineBaseTensorLift f M P k (op ⊤) ((1 : X.presheaf.obj (op ⊤)) ⊗ₜ[R,a (op ⊤)] m) = _
    rw [affineBaseTensorLift_one_tmul,
      show topRestriction (op (⊤ : X.Opens)) = 𝟙 _ from Subsingleton.elim _ _, P.map_id]
    rfl

/-- The tensor presheaf is left adjoint to its scalar-restricted global sections. -/
def affineBaseTensorPresheafAdjunction :
    affineBaseTensorPresheafFunctor f ⊣ affineBasePresheafΓ f :=
  Adjunction.mkOfHomEquiv
    { homEquiv := affineBaseTensorPresheafHomEquiv f
      homEquiv_naturality_left_symm := fun {M N P} k g ↦ by
        ext U : 1
        apply ModuleCat.ExtendScalars.hom_ext
        intro m
        change affineBaseTensorLift f M P (k ≫ g) U ((1 : X.presheaf.obj U) ⊗ₜ[R,a U] m) =
          affineBaseTensorLift f N P g U
            ((ModuleCat.extendScalars (a U)).map k ((1 : X.presheaf.obj U) ⊗ₜ[R,a U] m))
        rw [ModuleCat.ExtendScalars.map_tmul, affineBaseTensorLift_one_tmul,
          affineBaseTensorLift_one_tmul]
        rfl
      homEquiv_naturality_right := fun {M P Q} k g ↦ by
        ext m
        change (ModuleCat.extendRestrictScalarsAdj (a (op ⊤))).homEquiv _ _
            (k.app (op ⊤) ≫ g.app (op ⊤)) m =
          g.app (op ⊤) ((ModuleCat.extendRestrictScalarsAdj (a (op ⊤))).homEquiv _ _
            (k.app (op ⊤)) m)
        rfl }

/-- Global sections of a module sheaf viewed as a module over the affine base. -/
def affineBaseΓ : X.Modules ⥤ ModuleCat.{u} R :=
  Scheme.Modules.toPresheafOfModules X ⋙ affineBasePresheafΓ f

private theorem affineBaseSectionRingHom_top :
    a (op ⊤) = f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom := by
  have h : ((⊤ : X.Opens).leTop).op = 𝟙 (op (⊤ : X.Opens)) := Subsingleton.elim _ _
  change (((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop) ≫
    X.presheaf.map ((⊤ : X.Opens).leTop).op).hom = _
  have hg := (congrArg (fun i : op (⊤ : X.Opens) ⟶ op (⊤ : X.Opens) ↦ X.presheaf.map i) h).trans
    (X.presheaf.map_id (op (⊤ : X.Opens)))
  rw [hg, Category.comp_id]
  rfl

/-- Taking global sections over the affine base agrees with taking sections
of the actual pushforward. -/
def pushforwardAffineBaseΓIso :
    Scheme.Modules.pushforward f ⋙ moduleSpecΓFunctor (R := CommRingCat.of R) ≅ affineBaseΓ f :=
  NatIso.ofComponents (fun P ↦ by
    let Y := Spec (CommRingCat.of R)
    let V : Y.Opens := ⊤
    let j : op V ⟶ op V :=
      (Limits.initialOpOfTerminal Limits.isTerminalTop).to (op V)
    let d := (Y.presheaf.map j).hom
    have hd : d = RingHom.id Γ(Y, V) := by
      change (Y.presheaf.map j).hom = _
      have hj : j = 𝟙 (op V) := Subsingleton.elim _ _
      have h := (congrArg (fun i : op V ⟶ op V ↦ Y.presheaf.map i) hj).trans
        (Y.presheaf.map_id (op V))
      exact congrArg CommRingCat.Hom.hom h
    let c := (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
    let b := f.appTop.hom
    let P₀ := P.val.obj (op ⊤)
    let P₁ := (ModuleCat.restrictScalars b).obj P₀
    let e := (ModuleCat.restrictScalars c).mapIso (ModuleCat.restrictScalarsId'App d hd P₁)
    exact e ≪≫ (ModuleCat.restrictScalarsComp'App c b (a (op ⊤))
      (affineBaseSectionRingHom_top f) P₀).symm)
    (fun k ↦ by ext z; rfl)

/-- The sheaf associated to the sectionwise scalar extensions. -/
def affineBaseTensorSheafFunctor : ModuleCat.{u} R ⥤ X.Modules :=
  affineBaseTensorPresheafFunctor f ⋙ PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)

private def affineBaseTensorSheafAdjunction :
    affineBaseTensorSheafFunctor f ⊣ affineBaseΓ f :=
  (affineBaseTensorPresheafAdjunction f).comp
    (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj))

/-- Pulling back an associated sheaf from an affine base is naturally
isomorphic to sheafifying the sectionwise scalar extensions. -/
def tildePullbackAffineBaseFunctorIso :
    tilde.functor (CommRingCat.of R) ⋙ Scheme.Modules.pullback f ≅
      affineBaseTensorSheafFunctor f :=
  ((tilde.adjunction (R := CommRingCat.of R)).comp
    (Scheme.Modules.pullbackPushforwardAdjunction f)).leftAdjointUniq
      ((affineBaseTensorSheafAdjunction f).ofNatIsoRight (pushforwardAffineBaseΓIso f).symm)

/-- The affine-base pullback comparison evaluated at a coefficient module. -/
def tildePullbackAffineBaseIso :
    (Scheme.Modules.pullback f).obj (tilde M) ≅
      (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
        (affineBaseTensorPresheaf f M) :=
  (tildePullbackAffineBaseFunctorIso f).app M

/-- The section of the actual pullback represented by a pure tensor on an open. -/
def tildePullbackAffineBaseSection (U : X.Opens) (r : Γ(X, U)) (m : M) :
    Γ((Scheme.Modules.pullback f).obj (tilde M), U) :=
  (tildePullbackAffineBaseIso f M).inv.val.app (op U)
    (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
      (affineBaseTensorPresheaf f M)).app (op U) (r ⊗ₜ[R,a (op U)] m))

/-- Pullback tensor sections restrict by restriction of their coefficients. -/
@[simp]
theorem tildePullbackAffineBaseSection_restrict {U V : X.Opens}
    (i : V ⟶ U) (r : Γ(X, U)) (m : M) :
    ((Scheme.Modules.pullback f).obj (tilde M)).val.map i.op
        (tildePullbackAffineBaseSection f M U r m) =
      tildePullbackAffineBaseSection f M V (X.presheaf.map i.op r) m := by
  let α := ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
      (affineBaseTensorPresheaf f M)) ≫ (tildePullbackAffineBaseIso f M).inv.val
  change _ = α.app (op V) ((X.presheaf.map i.op r) ⊗ₜ[R,a (op V)] m)
  rw [← affineBaseTensorPresheaf_map_tmul f M i.op]
  exact (PresheafOfModules.naturality_apply α i.op (r ⊗ₜ[R,a (op U)] m)).symm

/-- Applying a coefficient-module morphism to a pullback tensor section
applies it to the module coordinate of the tensor. -/
@[simp]
theorem tildePullbackAffineBaseSection_map {N : ModuleCat.{u} R} (k : M ⟶ N)
    (U : X.Opens) (r : Γ(X, U)) (m : M) :
    ((Scheme.Modules.pullback f).map ((tilde.functor (CommRingCat.of R)).map k)).app U
        (tildePullbackAffineBaseSection f M U r m) =
      tildePullbackAffineBaseSection f N U r (k m) := by
  let F := affineBaseTensorPresheafFunctor f
  let L := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit
  let I := tildePullbackAffineBaseFunctorIso f
  let z : (F.obj M).obj (op U) := r ⊗ₜ[R,a (op U)] m
  let y := (η.app (F.obj M)).app (op U) z
  have h := congrArg (fun φ : L.obj (F.obj M) ⟶ (Scheme.Modules.pullback f).obj (tilde N) ↦
    φ.val.app (op U) y) (I.inv.naturality k)
  have hη := congrArg (fun φ : F.obj M ⟶ (L.obj (F.obj N)).val ↦ φ.app (op U) z)
    (η.naturality (F.map k))
  change _ = (I.inv.app N).val.app (op U) ((η.app (F.obj N)).app (op U) ((F.map k).app (op U) z))
  exact h.symm.trans (congrArg ((I.inv.app N).val.app (op U)) hη.symm)

end QtSelection.Geometry.Canonical
