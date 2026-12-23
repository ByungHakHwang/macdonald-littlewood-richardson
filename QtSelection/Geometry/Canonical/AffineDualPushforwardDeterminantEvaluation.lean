import QtSelection.Geometry.Canonical.AffineTwistedDualNativeEvaluation

/-!
# Evaluation of the inverse affine determinant comparison
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

set_option hygiene false
local notation "B" => CommRingCat.of R
local notation "C" => CommRingCat.of A
local notation "X" => Spec (B)
local notation "Y" => Spec (C)
local notation "p" => Spec.algebraMap R A
local notation "E" => (Scheme.Modules.pushforward (p)).obj (SheafOfModules.unit (Y).ringCatSheaf)
local notation "WT" => tilde (R := B) W
local notation "M" => ModuleCat.of R ((A →ₗ[R] R) ⊗[R] W)
local notation "D" => affineAlgebraDual R A
local notation "T[" H "]" => ModuleCat.of A (A ⊗[R] H)
local notation "Dets[" H "," e "]" => affineDeterminantAssociatedIso R A W H e
local notation "I[" H "," e "]" => affinePushforwardDualTensorIsoOfDeterminant R A W H e
local notation "S" => affineTwistedDualAssociatedIso R A W
set_option hygiene true

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
  (W : ModuleCat.{u} R)

private def nativeDualTensorToProjection :
    ((A →ₗ[R] R) ⊗[R] W) ≃ₗ[R] (A ⊗[R] W) ⊗[A] D :=
  (TensorProduct.comm R (A →ₗ[R] R) W).trans (affineDualProjectionFormula R A W)

private theorem nativeDualTensorToProjection_eval (z : (A →ₗ[R] R) ⊗[R] W) (b : A) :
    (affineDualProjectionToCoinduced R A W (nativeDualTensorToProjection R A W z)).eval b =
      dualTensorHom R A W z b := by
  induction z using TensorProduct.inductionOn with
  | tmul φ w =>
    change (affineDualProjectionToCoinduced R A W
      (((1 : A) ⊗ₜ[R] w) ⊗ₜ[A] (AffineCoinduced.linearEquiv R A R).symm φ)).eval b = _
    rw [affineDualProjectionToCoinduced_tmul_eval, one_mul]
    rfl
  | add z₁ z₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, ← h₁, ← h₂]

/-- A native generator of the pulled-back determinant line, seen as a
section of its affine direct image. -/
def affineDeterminantPullbackGenerator (H : ModuleCat.{u} R) (U : (X).Opens) (z : T[H]) :
    Γ((Scheme.Modules.pushforward (p)).obj
      ((Scheme.Modules.pullback (p)).obj (tilde (R := B) H)), U) :=
  (affineDeterminantPullbackTildeIso R A H).inv.val.app (op ((p) ⁻¹ᵁ U))
    (tilde.toOpen (T[H]) ((p) ⁻¹ᵁ U) z)

/-- The associated-module part of the inverse affine determinant
comparison acts by the native determinant and projection equivalences. -/
theorem affineDeterminantAssociatedIso_inv_apply_native
    (H : ModuleCat.{u} R) (e : (A ⊗[R] H) ≃ₗ[A] (A ⊗[R] W) ⊗[A] D)
    (U : (X).Opens) (z : T[H]) :
    (Dets[H,e]).inv.app U (affineDeterminantPullbackGenerator R A H U z) =
      tilde.toOpen (M) U ((nativeDualTensorToProjection R A W).symm (e z)) := by
  let v := nativeDualTensorToProjection R A W
  let z₀ := v.symm (e z)
  let t := affineDeterminantPullbackGenerator R A H U z
  let a := tilde.toOpen (M) U z₀
  let d := (Dets[H,e])
  have hz : e.symm (v z₀) = z :=
    (congrArg e.symm (v.apply_symm_apply (e z))).trans (e.symm_apply_apply z)
  have ha : d.hom.app U a = t := by
    have h := affineDeterminantAssociatedIso_hom_apply_native R A W H e U z₀
    change d.hom.app U a = affineDeterminantPullbackGenerator R A H U (e.symm (v z₀)) at h
    exact h.trans (congrArg (affineDeterminantPullbackGenerator R A H U) hz)
  exact (congrArg (d.inv.app U) ha).symm.trans (congr($(d.hom_inv_id).app U a))

section Finite

variable [Module.Finite R A] [Module.Projective R A]

local notation "Z" => schemeModuleTensor
  (schemeModuleInternalHom (E) (SheafOfModules.unit (X).ringCatSheaf)) (WT)

/-- Evaluate an affine twisted-dual section on the coefficient generator
of the finite ordered algebra. -/
def affineTwistedDualEvaluationAt (U : (X).Opens) (b : A) (m : Γ(Z, U)) : Γ(WT, U) :=
  schemeModuleInternalHomSectionEval (E) (WT) U
    ((schemeModuleDualTensorInternalHomMap (E) (WT)).app U m)
    ((affinePushforwardUnitIsoTilde R A).inv.app U (tilde.toOpen (ModuleCat.of R A) U b))

/-- The inverse determinant comparison, evaluated on a native generator
of the finite algebra, is the line-valued coinduction pairing. -/
theorem affinePushforwardDualTensorIsoOfDeterminant_inv_eval_native
    (H : ModuleCat.{u} R) (e : (A ⊗[R] H) ≃ₗ[A] (A ⊗[R] W) ⊗[A] D)
    (U : (X).Opens) (z : T[H]) (b : A) :
    affineTwistedDualEvaluationAt R A W U b
      ((I[H,e]).inv.app U (affineDeterminantPullbackGenerator R A H U z)) =
    tilde.toOpen W U ((affineDualProjectionToCoinduced R A W (e z)).eval b) := by
  let v := nativeDualTensorToProjection R A W
  let z₀ := v.symm (e z)
  let t := affineDeterminantPullbackGenerator R A H U z
  let a := tilde.toOpen (M) U z₀
  let i := I[H,e]
  let d := Dets[H,e]
  let s := S
  let k := affineTwistedDualEvaluationAt R A W U b
  have hComp : i.inv = d.inv ≫ s.inv :=
    affinePushforwardDualTensorIsoOfDeterminant_inv_assoc R A W H e
  have hb := affineDeterminantAssociatedIso_inv_apply_native R A W H e U z
  have hc : i.inv.app U t = s.inv.app U a :=
    (congr($(hComp).app U t)).trans (congrArg (s.inv.app U) hb)
  have hd : k (s.inv.app U a) = tilde.toOpen W U (dualTensorHom R A W z₀ b) :=
    affineTwistedDualAssociatedIso_inv_toOpen_eval R A W U z₀ b
  have hEval : dualTensorHom R A W z₀ b = (affineDualProjectionToCoinduced R A W (e z)).eval b :=
    (nativeDualTensorToProjection_eval R A W z₀ b).symm.trans
      (congrArg (fun x : (A ⊗[R] W) ⊗[A] D ↦ (affineDualProjectionToCoinduced R A W x).eval b)
        (v.apply_symm_apply (e z)))
  change k (i.inv.app U t) = tilde.toOpen W U ((affineDualProjectionToCoinduced R A W (e z)).eval b)
  calc
    k (i.inv.app U t) = k (s.inv.app U a) := congrArg k hc
    _ = tilde.toOpen W U (dualTensorHom R A W z₀ b) := hd
    _ = _ := congrArg (fun w : W ↦ tilde.toOpen W U w) hEval

end Finite

end QtSelection.Geometry.Canonical
