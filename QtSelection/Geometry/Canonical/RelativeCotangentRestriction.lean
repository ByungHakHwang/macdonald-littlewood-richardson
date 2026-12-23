import QtSelection.Geometry.Canonical.RelativeCotangentAffine
import QtSelection.Geometry.Canonical.OpenRestrictionSheafification

/-!
# Restriction of relative cotangent modules to open immersions
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

/-- A coefficient-ring isomorphism over the base induces a bijection on
the two relative differential modules. -/
theorem kaehlerMap_bijective_of_iso {S R T : CommRingCat.{u}} (a : S ⟶ R)
    (b : S ⟶ T) (e : R ≅ T) (he : 𝟙 S ≫ b = a ≫ e.hom) :
    Function.Bijective (CommRingCat.KaehlerDifferential.map (g := 𝟙 S) (g' := e.hom) he).hom := by
  let : Algebra S R := a.hom.toAlgebra
  let : Algebra S T := b.hom.toAlgebra
  let : Algebra R T := e.hom.hom.toAlgebra
  let : IsScalarTower S R T := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom ((Category.id_comp b).symm.trans he))
  let : IsLocalization (⊥ : Submonoid R) T := IsLocalization.of_le_isUnit_of_bijective
    (by simp [Algebra.algebraMapSubmonoid]) (ConcreteCategory.bijective_of_isIso e.hom)
  let g := (CommRingCat.KaehlerDifferential.map (g := 𝟙 S) (g' := e.hom) he).hom
  let : IsLocalizedModule (⊥ : Submonoid R) g := KaehlerDifferential.isLocalizedModule_map S R T ⊥
  constructor
  · intro x y hxy
    obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := (⊥ : Submonoid R)) (f := g) hxy
    have h₁ : (c : R) = 1 := c.property
    simpa only [Submonoid.smul_def, h₁, one_smul] using hc
  · intro y
    obtain ⟨⟨x, c⟩, hc⟩ := IsLocalizedModule.surj (⊥ : Submonoid R) g y
    have h₁ : (c : R) = 1 := c.property
    have hxy : y = g x := by simpa only [Submonoid.smul_def, h₁, one_smul] using hc
    exact ⟨x, hxy.symm⟩

set_option quotPrecheck false
set_option hygiene false
local notation "PX" => relativeCotangentPresheaf S (i ≫ f)
local notation "PY" => relativeCotangentPresheaf S f
local notation "RX" => Functor.obj (schemePresheafRestrict i) PY
set_option hygiene true

variable (S : Type u) [CommRing S] {X Y : Scheme.{u}}
  (i : X ⟶ Y) [IsOpenImmersion i] (f : Y ⟶ Spec (CommRingCat.of S))

private theorem affineBaseSections_comp_appIso_inv (U : X.Opens) :
    (affineBaseSections S (i ≫ f)).app (op U) ≫ (i.appIso U).inv =
      (affineBaseSections S f).app (op (i ''ᵁ U)) := by
  have hU : U ≤ i ⁻¹ᵁ ⊤ := by simp
  have hTop : i.appLE (⊤ : Y.Opens) U hU = i.appTop ≫ X.presheaf.map U.leTop.op := by
    simp only [Scheme.Hom.appTop, Scheme.Hom.appLE]
    rfl
  have hLoc : (i.appTop ≫ X.presheaf.map U.leTop.op) ≫ (i.appIso U).inv =
      Y.presheaf.map (i ''ᵁ U).leTop.op := by
    rw [← hTop, i.appLE_appIso_inv]
    rfl
  change ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ (i ≫ f).appTop ≫
      X.presheaf.map U.leTop.op) ≫ (i.appIso U).inv =
    (Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appTop ≫ Y.presheaf.map (i ''ᵁ U).leTop.op
  rw [Scheme.Hom.comp_appTop]
  simp only [Category.assoc]
  rw [← Category.assoc i.appTop, hLoc]

private def relativeCotangentOpenComponent (U : X.Opens) :
    (PX).obj (op U) ≅ (RX).obj (op U) := by
  let a := (affineBaseSections S (i ≫ f)).app (op U)
  let b := (affineBaseSections S f).app (op (i ''ᵁ U))
  let e := (i.appIso U).symm
  have h : 𝟙 (CommRingCat.of S) ≫ b = a ≫ e.hom :=
    (Category.id_comp b).trans (affineBaseSections_comp_appIso_inv S i f U).symm
  exact (LinearEquiv.ofBijective (CommRingCat.KaehlerDifferential.map h).hom
    (kaehlerMap_bijective_of_iso a b e h)).toModuleIso

private theorem relativeCotangentOpenComponent_hom_d (U : X.Opens) (z : Γ(X, U)) :
    (relativeCotangentOpenComponent S i f U).hom (CommRingCat.KaehlerDifferential.d z) =
      CommRingCat.KaehlerDifferential.d ((i.appIso U).inv z) := by
  unfold relativeCotangentOpenComponent
  exact CommRingCat.KaehlerDifferential.map_d
    ((Category.id_comp _).trans (affineBaseSections_comp_appIso_inv S i f U).symm) z

/-- Relative Kähler differentials of section rings commute with restriction
along an open immersion. -/
def relativeCotangentPresheafRestrictIso : PX ≅ RX := by
  refine PresheafOfModules.isoMk (fun U ↦ relativeCotangentOpenComponent S i f U.unop) ?_
  intro U V h
  apply CommRingCat.KaehlerDifferential.ext
  intro x
  let hY := i.opensFunctor.op.map h
  change (relativeCotangentOpenComponent S i f V.unop).hom
      ((PX).map h (CommRingCat.KaehlerDifferential.d x)) =
    (PY).map hY ((relativeCotangentOpenComponent S i f U.unop).hom
      (CommRingCat.KaehlerDifferential.d x))
  have hX := PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map_d
    (affineBaseSections S (i ≫ f)) h x
  have hYd := PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map_d
    (affineBaseSections S f) hY ((i.appIso U.unop).inv x)
  have hSec := congr($(i.appIso_inv_naturality h) x)
  exact (congrArg (fun z : (PX).obj V ↦ (relativeCotangentOpenComponent S i f V.unop).hom z)
    hX).trans <| (relativeCotangentOpenComponent_hom_d S i f V.unop (X.presheaf.map h x)).trans <|
      (congrArg CommRingCat.KaehlerDifferential.d hSec).trans <| hYd.symm.trans <|
        congrArg (fun z : (PY).obj (i.opensFunctor.op.obj U) ↦ (PY).map hY z)
          (relativeCotangentOpenComponent_hom_d S i f U.unop x).symm

@[simp]
theorem relativeCotangentPresheafRestrictIso_hom_app_d (U : X.Opens) (x : Γ(X, U)) :
    (relativeCotangentPresheafRestrictIso S i f).hom.app (op U)
        (CommRingCat.KaehlerDifferential.d x) =
      CommRingCat.KaehlerDifferential.d ((i.appIso U).inv x) :=
  relativeCotangentOpenComponent_hom_d S i f U x

end QtSelection.Geometry.Canonical
