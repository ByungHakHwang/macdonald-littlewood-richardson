import QtSelection.Geometry.Canonical.SchemeModuleDualHomAffineOpen
import Mathlib.Algebra.Module.FinitePresentation

/-!
# Internal Hom of associated module sheaves
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite PrimeSpectrum

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {R : CommRingCat.{u}} (M N : ModuleCat.{u} R)

local notation "I" => schemeModuleInternalHom (tilde M) (tilde N)
local notation "E" => (moduleSpecΓFunctor (R := R)).obj I
local notation "res[" U "]" => (I).val.map ((homOfLE (show U ≤ ⊤ from le_top)).op)
local notation "ev[" U "]" => schemeModuleInternalHomSectionEval (tilde M) (tilde N) U

private def tildeHomTop (f : M →ₗ[R] N) : E :=
  (schemeModuleInternalHomSectionsTopEquiv (tilde M) (tilde N)).symm
    (tilde.map (ModuleCat.ofHom (X := M) (Y := N) f))

private theorem tildeHomTop_eval (f : M →ₗ[R] N) (U : (Spec R).Opens) (x : M) :
    ev[U] (res[U] (tildeHomTop M N f)) (tilde.toOpen M U x) = tilde.toOpen N U (f x) := by
  let g := ModuleCat.ofHom (X := M) (Y := N) f
  change ((tilde.map g).val.app (op U)) (tilde.toOpen M U x) = _
  exact congrArg (fun k ↦ k x) (tilde.toOpen_map_app g U)

private theorem tildeHomTop_eval_top (f : M →ₗ[R] N) (x : M) :
    ev[⊤] (tildeHomTop M N f) (tilde.toOpen M ⊤ x) = tilde.toOpen N ⊤ (f x) := by
  change ((tilde.map (ModuleCat.ofHom (X := M) (Y := N) f)).val.app (op ⊤)) (tilde.toOpen M ⊤ x) = _
  exact congrArg (fun k ↦ k x) (tilde.toOpen_map_app (ModuleCat.ofHom f) ⊤)

private def tildeHomTopLinear : (M →ₗ[R] N) →ₗ[R] E where
  toFun := tildeHomTop M N
  map_add' f g := by
    apply (specModuleInternalHomSectionEquiv (tilde M) (tilde N)).injective
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (tilde.toOpen M ⊤)).2 x
    change ev[⊤] (tildeHomTop M N (f + g)) (tilde.toOpen M ⊤ x) =
      ev[⊤] (tildeHomTop M N f + tildeHomTop M N g) (tilde.toOpen M ⊤ x)
    simp only [map_add, LinearMap.add_apply, tildeHomTop_eval_top]
  map_smul' r f := by
    apply (specModuleInternalHomSectionEquiv (tilde M) (tilde N)).injective
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (tilde.toOpen M ⊤)).2 x
    have h := ((ev[⊤]).restrictScalars R).map_smul r (tildeHomTop M N f)
    change ev[⊤] (tildeHomTop M N (r • f)) (tilde.toOpen M ⊤ x) =
      ev[⊤] (r • tildeHomTop M N f) (tilde.toOpen M ⊤ x)
    calc
      _ = tilde.toOpen N ⊤ (r • f x) := tildeHomTop_eval_top M N (r • f) x
      _ = r • tilde.toOpen N ⊤ (f x) := (tilde.toOpen N ⊤).hom.map_smul r (f x)
      _ = r • (ev[⊤] (tildeHomTop M N f) (tilde.toOpen M ⊤ x)) :=
        congrArg (fun y : Γ(tilde N, ⊤) ↦ r • y) (tildeHomTop_eval_top M N f x).symm
      _ = _ := (congrArg (fun k : Γ(tilde M, ⊤) →ₗ[Γ(Spec R, ⊤)] Γ(tilde N, ⊤) ↦
        k (tilde.toOpen M ⊤ x)) h).symm

private def tildeHomTopEquiv : (M →ₗ[R] N) ≃ₗ[R] E := by
  apply LinearEquiv.ofBijective (tildeHomTopLinear M N)
  let h : (M ⟶ N) ≃ (M →ₗ[R] N) := ModuleCat.homEquiv
  let e : (M →ₗ[R] N) ≃ (tilde M ⟶ tilde N) :=
    h.symm.trans (tilde.fullyFaithfulFunctor (R := R)).homEquiv
  change Function.Bijective (fun f ↦
    (schemeModuleInternalHomSectionsTopEquiv (tilde M) (tilde N)).symm (e f))
  exact (schemeModuleInternalHomSectionsTopEquiv (tilde M) (tilde N)).symm.bijective.comp e.bijective

variable [Module.FinitePresentation R M]

private theorem tildeInternalHom_isLocalizing : IsLocalizing (modulesSpecToSheaf.obj I) := by
  intro r
  let U : (Spec R).Opens := basicOpen r
  let W := Γ(Spec R, U)
  let q := Submonoid.powers r
  let m : M →ₗ[R] Γ(tilde M, U) := (tilde.toOpen M U).hom
  let n : N →ₗ[R] Γ(tilde N, U) := (tilde.toOpen N U).hom
  let : IsLocalizedModule q m := inferInstanceAs (IsLocalizedModule.Away r (tilde.toOpen M (basicOpen r)).hom)
  let : IsLocalizedModule q n := inferInstanceAs (IsLocalizedModule.Away r (tilde.toOpen N (basicOpen r)).hom)
  let : IsLocalization q W := inferInstanceAs (IsLocalization.Away r Γ(Spec R, basicOpen r))
  let e := (schemeModuleInternalHomAffineOpenEquiv (tilde M) (tilde N) U
    (IsAffineOpen.Spec_basicOpen r)).restrictScalars R
  let ρ := ((modulesSpecToSheaf.obj I).obj.map (basicOpen r).leTop.op).hom
  let g := IsLocalizedModule.mapExtendScalars q m n W
  have hg : e.toLinearMap.comp (ρ.comp (tildeHomTopEquiv M N).toLinearMap) = g := by
    apply LinearMap.ext
    intro f
    apply LinearMap.restrictScalars_injective R
    apply IsLocalizedModule.linearMap_ext q m n
    ext x
    change ev[U] (res[U] (tildeHomTop M N f)) (m x) = g f (m x)
    calc
      _ = n (f x) := tildeHomTop_eval M N f U x
      _ = _ := by simp [g, IsLocalizedModule.mapExtendScalars, IsLocalizedModule.map_apply]
  apply (IsLocalizedModule.comp_iff_of_bijective_right q _ (tildeHomTopEquiv M N).bijective).mp
  apply (IsLocalizedModule.comp_iff_of_bijective_left q _ e.bijective).mp
  rw [hg]
  exact Module.FinitePresentation.isLocalizedModule_mapExtendScalars q m n W

/-- Internal Hom from a finitely presented associated sheaf to another
associated sheaf is induced by the module of linear maps. -/
def tildeInternalHomIso :
    I ≅ tilde (ModuleCat.of R (M →ₗ[R] N)) := by
  let : IsIso (I).fromTildeΓ :=
    (isIso_fromTildeΓ_iff_isLocalizing I).mpr (tildeInternalHom_isLocalizing M N)
  exact (asIso (I).fromTildeΓ).symm ≪≫
    (tilde.functor R).mapIso (tildeHomTopEquiv M N).symm.toModuleIso

/-- Evaluating the inverse comparison on generators amounts to applying the
original linear map before passing to sections. -/
@[simp]
theorem tildeInternalHomIso_inv_toOpen_eval (U : (Spec R).Opens)
    (f : M →ₗ[R] N) (x : M) :
    ev[U] ((tildeInternalHomIso M N).inv.app U
        (tilde.toOpen (ModuleCat.of R (M →ₗ[R] N)) U f)) (tilde.toOpen M U x) =
      tilde.toOpen N U (f x) := by
  let H := ModuleCat.of R (M →ₗ[R] N)
  let e : H ≅ E := (tildeHomTopEquiv M N).toModuleIso
  let j := ((I).fromTildeΓ).val.app (op U)
  have h₁ : (tilde.map e.hom).val.app (op U) (tilde.toOpen H U f) =
      tilde.toOpen E U (tildeHomTop M N f) :=
    congrArg (fun k ↦ k f) (tilde.toOpen_map_app e.hom U)
  have h₂ : j (tilde.toOpen E U (tildeHomTop M N f)) =
      res[U] (tildeHomTop M N f) :=
    congrArg (fun k ↦ k (tildeHomTop M N f)) ((I).toOpen_fromTildeΓ_app U)
  have h : (tildeInternalHomIso M N).inv.app U (tilde.toOpen H U f) =
      res[U] (tildeHomTop M N f) := (congrArg j h₁).trans h₂
  exact (congrArg (fun φ ↦ ev[U] φ (tilde.toOpen M U x)) h).trans (tildeHomTop_eval M N f U x)

end QtSelection.Geometry.Canonical
