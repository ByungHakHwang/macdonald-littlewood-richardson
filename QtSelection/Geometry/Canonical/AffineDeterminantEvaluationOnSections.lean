import QtSelection.Geometry.Canonical.AffineDualPushforwardDeterminantEvaluation
import QtSelection.Geometry.Canonical.SchemeModuleInternalDualPullback
import QtSelection.Geometry.Canonical.TildeAffinePullbackAlgebraUnit

/-!
# Native sections under a pulled-back affine determinant functional
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

local notation "O[" Q "]" => SheafOfModules.unit (Q).ringCatSheaf

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
  (H : ModuleCat.{u} R) (v : H →ₗ[R] R)

local notation "X" => Spec (CommRingCat.of R)
local notation "Y" => Spec (CommRingCat.of A)
local notation "b" => Spec.algebraMap R A
local notation "T" => ModuleCat.of A (A ⊗[R] H)
local notation "v₀" => ModuleCat.ofHom («X» := H) («Y» := ModuleCat.of R R) v
local notation "v₁" => LinearMap.liftBaseChange A ((Algebra.linearMap R A).comp v)

/-- The actual pullback of a linear functional on an associated module. -/
def affineDeterminantPullbackFunctional :
    (Scheme.Modules.pullback (b)).obj (tilde H) ⟶ O[Y] :=
  (Scheme.Modules.pullback (b)).map ((tilde.functor (CommRingCat.of R)).map (v₀)) ≫
    (schemeModulePullbackUnitIso (b)).hom

/-- The actual pullback of the functional is its scalar extension in
the native tensor coordinates. -/
theorem affineDeterminantPullbackFunctional_eq_tilde :
    affineDeterminantPullbackFunctional R A H v =
      (affineDeterminantPullbackTildeIso R A H).hom ≫
        (tilde.functor (CommRingCat.of A)).map (ModuleCat.ofHom («X» := T) («Y» := ModuleCat.of A A) (v₁)) := by
  apply tildePullbackAffineHom_ext_of_top_generators (b) H
  intro x
  let a := tilde.toOpen (R := CommRingCat.of R) H ⊤ x
  let z := schemeModulePullbackSectionHom (b) (tilde H) ⊤ a
  let f : tilde H ⟶ O[X] := (tilde.functor (CommRingCat.of R)).map (v₀)
  let e := affineDeterminantPullbackTildeIso R A H
  let ψ := ModuleCat.ofHom («X» := T) («Y» := ModuleCat.of A A) (v₁)
  let u := (1 : A) ⊗ₜ[R] x
  have hl : (affineDeterminantPullbackFunctional R A H v).app ⊤ z =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv (algebraMap R A (v x)) := by
    have hE : ((Scheme.Modules.pullback (b)).map f).app ⊤ z =
        schemeModulePullbackSectionHom (b) (O[X]) ⊤ (f.app ⊤ a) :=
      schemeModulePullbackSectionHom_naturality (b) f ⊤ a
    have hF : f.app ⊤ a = (Scheme.ΓSpecIso (CommRingCat.of R)).inv (v x) :=
      tilde_map_app_toOpen (R := CommRingCat.of R) (v₀) ⊤ x
    have hG := congrArg (fun q : CommRingCat.of R ⟶ Γ(Y, ⊤) ↦ q (v x))
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R A)))
    change (schemeModulePullbackUnitIso (b)).hom.app ⊤ (((Scheme.Modules.pullback (b)).map f).app ⊤ z) = _
    exact (congrArg ((schemeModulePullbackUnitIso (b)).hom.app ⊤) hE).trans
      ((schemeModulePullbackUnitIso_hom_section (b) ⊤ (f.app ⊤ a)).trans
        ((congrArg ((b).appTop) hF).trans hG.symm))
  have hr : e.hom.app ⊤ z = tilde.toOpen (R := CommRingCat.of A) (T) ⊤ u := by
    have h := tildePullbackAffineIso_hom_top_algebraUnit R A H (T) (Iso.refl _) x
    simp only [Iso.trans_refl, Iso.refl_hom] at h
    exact h
  have hψ : ψ u = algebraMap R A (v x) := by
    change (v₁) ((1 : A) ⊗ₜ[R] x) = _
    rw [LinearMap.liftBaseChange_tmul, one_smul]
    rfl
  change (affineDeterminantPullbackFunctional R A H v).app ⊤ z =
    ((tilde.functor (CommRingCat.of A)).map ψ).app ⊤ (e.hom.app ⊤ z)
  exact hl.trans ((congrArg (((tilde.functor (CommRingCat.of A)).map ψ).app ⊤) hr).trans
    ((tilde_map_app_toOpen (R := CommRingCat.of A) ψ ⊤ u).trans
      (congrArg (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A A) ⊤) hψ))).symm

/-- Applying the direct image of the functional to a native determinant
generator over any open gives the native scalar evaluation. -/
theorem affineDeterminantPullbackFunctional_app_native (U : (X).Opens) (z : T) :
    ((Scheme.Modules.pushforward (b)).map (affineDeterminantPullbackFunctional R A H v)).app U
      (affineDeterminantPullbackGenerator R A H U z) =
    tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A A) ((b) ⁻¹ᵁ U) ((v₁) z) := by
  let e := affineDeterminantPullbackTildeIso R A H
  let W := (b) ⁻¹ᵁ U
  let x := tilde.toOpen (R := CommRingCat.of A) (T) W z
  let ψ := ModuleCat.ofHom («X» := T) («Y» := ModuleCat.of A A) (v₁)
  change (affineDeterminantPullbackFunctional R A H v).app W (e.inv.app W x) = _
  rw [affineDeterminantPullbackFunctional_eq_tilde]
  change ((tilde.functor (CommRingCat.of A)).map ψ).app W (e.hom.app W (e.inv.app W x)) = _
  exact (congrArg (((tilde.functor (CommRingCat.of A)).map ψ).app W)
    (congr($(e.inv_hom_id).app W x))).trans
      (tilde_map_app_toOpen (R := CommRingCat.of A) ψ W z)

end QtSelection.Geometry.Canonical
