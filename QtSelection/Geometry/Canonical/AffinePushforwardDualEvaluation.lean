import QtSelection.Geometry.Canonical.AffineDualPushforward

/-!
# Evaluation of the affine internal dual on coefficient generators
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

section Abstract

set_option hygiene false
local notation "OX" => SheafOfModules.unit (Spec R).ringCatSheaf
local notation "V" => ModuleCat.of R (M →ₗ[R] R)
set_option hygiene true

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R) [Module.FinitePresentation R M]
  (P : (Spec R).Modules) (e : P ≅ tilde M)

/-- An affine module associated to a finite presentation has the
associated ordinary dual as its internal dual. -/
def affineAssociatedDualIso :
    schemeModuleInternalHom P (OX) ≅ tilde (V) :=
  (schemeModuleInternalHomFunctor (OX)).mapIso e.symm.op ≪≫
    tildeInternalHomIso M (ModuleCat.of R R)

/-- The associated internal dual on native generators evaluates the
original functional on the original vector. -/
theorem affineAssociatedDualIso_inv_toOpen_eval (U : (Spec R).Opens)
    (τ : M →ₗ[R] R) (b : M) :
    schemeModuleInternalHomSectionEval P (OX) U
      ((affineAssociatedDualIso M P e).inv.app U (tilde.toOpen (V) U τ))
      (e.inv.app U (tilde.toOpen M U b)) =
    tilde.toOpen (ModuleCat.of R R) U (τ b) := by
  let d := (schemeModuleInternalHomFunctor (OX)).mapIso e.symm.op
  let i := tildeInternalHomIso M (ModuleCat.of R R)
  let v := tilde.toOpen (V) U τ
  let z := tilde.toOpen M U b
  let s := (affineAssociatedDualIso M P e).inv.app U v
  have hs : (affineAssociatedDualIso M P e).inv ≫ d.hom = i.inv := by
    change (d ≪≫ i).inv ≫ d.hom = _
    simp
  have ht : d.hom.app U s = i.inv.app U v := by
    rw [← hs]
    rfl
  have h := schemeModuleInternalHomSectionEval_precomp (N := OX) e.inv U s
  have he : schemeModuleInternalHomSectionEval (tilde M) (OX) U (d.hom.app U s) z =
      schemeModuleInternalHomSectionEval P (OX) U s (e.inv.app U z) :=
    congrArg (fun q : Γ(tilde M, U) →ₗ[Γ(Spec R, U)] Γ(OX, U) ↦ q z) h
  exact he.symm.trans
    ((congrArg (fun q ↦ schemeModuleInternalHomSectionEval (tilde M) (OX) U q z) ht).trans
      (tildeInternalHomIso_inv_toOpen_eval M (ModuleCat.of R R) U τ b))

end Abstract

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
  [Module.Finite R A] [Module.Projective R A]

local notation "B" => CommRingCat.of R
local notation "U" => Spec (B)
local notation "V" => Spec (CommRingCat.of A)
local notation "p" => Spec.algebraMap R A
local notation "E" => (Scheme.Modules.pushforward (p)).obj (SheafOfModules.unit (V).ringCatSheaf)
local notation "O" => SheafOfModules.unit (U).ringCatSheaf
local notation "M" => ModuleCat.of R A
local notation "D" => ModuleCat.of R (A →ₗ[R] R)

/-- The inverse direct-image dual comparison evaluates a native functional
on the regular section represented by a coefficient generator. -/
theorem affinePushforwardUnitDualIsoTilde_inv_toOpen_eval (W : (U).Opens)
    (τ : A →ₗ[R] R) (b : A) :
    schemeModuleInternalHomSectionEval (E) (O) W
      ((affinePushforwardUnitDualIsoTilde R A).inv.app W (tilde.toOpen (D) W τ))
      ((affinePushforwardUnitIsoTilde R A).inv.app W (tilde.toOpen (M) W b)) =
    tilde.toOpen (ModuleCat.of R R) W (τ b) := by
  let : Module.FinitePresentation R A := Module.finitePresentation_of_projective R A
  let e := affinePushforwardUnitIsoTilde R A
  let i := affineAssociatedDualIso (R := B) (M) (E) e
  have hi : affinePushforwardUnitDualIsoTilde R A = i := rfl
  rw [hi]
  exact affineAssociatedDualIso_inv_toOpen_eval (R := B) (M) (E) e W τ b

end QtSelection.Geometry.Canonical
