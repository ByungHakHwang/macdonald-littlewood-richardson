/-
Adapted from the affine adjunction comparison in NYLL at
85d94d1c4ede2fc5ccd78348876dd22a290185e8, file
Nyll/SchemeTheory/Modules/Quasicoherent/TildePullback.lean.
Copyright (c) 2026 Anthropic, PBC. Local adaptation by Naganori Yamaguchi.
Released under Apache 2.0. See QtSelection/Upstream/NYLL/LICENSE and NOTICE.
-/
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Pullback of an associated module sheaf on affine schemes
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

variable {R A : CommRingCat.{u}} (f : R ⟶ A)

/-- The scalars of `R` act on the sections of a pushforward through `f`. -/
private theorem pushforward_smul_top (M : (Spec A).Modules) (r : R) (m : Γ(M, ⊤)) :
    (show Γ(M, ⊤) from
      r • (show Γ((Scheme.Modules.pushforward (Spec.map f)).obj M, ⊤) from m)) = f.hom r • m :=
  (congrArg (· • m) (congrArg (fun g : R ⟶ Γ(Spec A, ⊤) ↦ g.hom r)
    (Scheme.ΓSpecIso_inv_naturality f))).symm

private def affinePushforwardSectionsIso :
    Scheme.Modules.pushforward (Spec.map f) ⋙ moduleSpecΓFunctor (R := R) ≅
      moduleSpecΓFunctor (R := A) ⋙ ModuleCat.restrictScalars f.hom :=
  NatIso.ofComponents (fun M ↦ ModuleCat.isoMk (AddEquiv.refl Γ(M, ⊤)).toAddCommGrpIso
    fun r ↦ by ext m; exact (pushforward_smul_top f M r m).symm) (fun _ ↦ rfl)

/-- Affine pullback of an associated module sheaf agrees with extension
of scalars. -/
def tildePullbackAffineIso (M : ModuleCat.{u} R) :
    (Scheme.Modules.pullback (Spec.map f)).obj (tilde M) ≅
      tilde ((ModuleCat.extendScalars f.hom).obj M) :=
  (Adjunction.leftAdjointUniq
    ((tilde.adjunction (R := R)).comp (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)))
    (((ModuleCat.extendRestrictScalarsAdj f.hom).comp (tilde.adjunction (R := A))).ofNatIsoRight
      (affinePushforwardSectionsIso f).symm)).app M

/-- The scalar extension along an algebra map agrees with the usual
algebra tensor module. -/
def extendScalarsAlongAlgebraMapIso (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    (M : ModuleCat.{u} R) :
    (ModuleCat.extendScalars (algebraMap R A)).obj M ≅ ModuleCat.of A (A ⊗[R] M) := by
  let P := (ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A A)
  let : Module A P := inferInstanceAs (Module A A)
  let : IsScalarTower R A P := ⟨fun r a p ↦ by
    rw [Algebra.smul_def r a]
    change (algebraMap R A r * a) * (show A from p) = algebraMap R A r * (a * (show A from p))
    exact mul_assoc _ _ _⟩
  let e : P ≃ₗ[A] A := { toAddEquiv := AddEquiv.refl A, map_smul' := fun _ _ ↦ rfl }
  exact (TensorProduct.AlgebraTensorModule.congr e (LinearEquiv.refl R M)).toModuleIso

/-- The affine charts of an open and of its preimage form a commuting square. -/
theorem fromSpec_comp_eq_specMap_app_comp_fromSpec {X Y : Scheme.{u}} (f : Y ⟶ X)
    {U : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) :
    hV.fromSpec ≫ f = Spec.map (f.app U) ≫ hU.fromSpec := by
  rw [f.app_eq_appLE (U := U)]
  exact (IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl).symm

end QtSelection.Geometry.Canonical
