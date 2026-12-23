import QtSelection.Geometry.Character.SchurHomTor
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Propagation of absent equivariant Hom from degree zero Tor

A finite module over a local ring has an averaging projector. Its residue
module is degree-zero Tor with the residue field. If the projector vanishes
there, it vanishes on the module and on all its higher Tor groups.
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace QtSelection.Geometry.Character

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "W" => ModuleCat.of R C
local notation "m" => IsLocalRing.maximalIdeal R
set_option hygiene true

variable {R G S C : Type u} [CommRing R] [IsLocalRing R]
  [Group G] [Fintype G] [Invertible (Fintype.card G : R)]
  [AddCommGroup S] [Module R S] [Module.Free R S] [Module.Finite R S]
  [AddCommGroup C] [Module R C]
variable {M : ModuleCat.{u} R}

private def residueTensorEquiv {E : Type u} [AddCommGroup E] [Module R E]
    (e : (R ⧸ m) ≃ₗ[R] C) : (E ⧸ (m • (⊤ : Submodule R E))) ≃ₗ[R] C ⊗[R] E :=
  (TensorProduct.quotTensorEquivQuotSMul E m).symm.trans (TensorProduct.congr e (LinearEquiv.refl R E))

private theorem residueTensorEquiv_mk {E : Type u} [AddCommGroup E] [Module R E]
    (e : (R ⧸ m) ≃ₗ[R] C) (x : E) :
    residueTensorEquiv e (Submodule.Quotient.mk x) = e 1 ⊗ₜ[R] x := by
  unfold residueTensorEquiv
  rw [LinearEquiv.trans_apply, TensorProduct.quotTensorEquivQuotSMul_symm_mk, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply]

set_option maxHeartbeats 1000000 in
/-- The residue Hom test can be performed using degree-zero Tor.
Finite test modules are required to be free so Hom commutes with Tor. -/
theorem torRepresentation_linHom_invariants_eq_bot_of_torZero
    (e : (R ⧸ m) ≃ₗ[R] C) (α : Representation R G S) (ρ : Representation R G M)
    [Module.Finite R (S →ₗ[R] M)]
    (h0 : (Representation.linHom α (torRepresentation W 0 ρ)).invariants = ⊥) (p : ℕ) :
    (Representation.linHom α (torRepresentation W p ρ)).invariants = ⊥ := by
  let E := ModuleCat.of R (S →ₗ[R] M)
  let γ := Representation.linHom α ρ
  let U := (tensoringLeft (ModuleCat.{u} R)).obj W
  let F := (Tor (ModuleCat.{u} R) 0).obj W
  let _ : F.Additive := leftDerived_additive U 0
  let _ : F.Linear R := leftDerived_linear R U 0
  let H := moduleFunctorLinearHomEquiv (S := S) (M := M) F
  let j := U.leftDerivedZeroIsoSelf
  let k := (j.app E).toLinearEquiv
  apply torRepresentation_linHom_invariants_eq_bot_of_residue_linHom_invariants_eq_bot α ρ _ W p
  apply eq_bot_iff.mpr
  intro x hx
  let y := (residueTensorEquiv e) x
  let z := k.symm y
  have hy' (x' : (S →ₗ[R] M) ⧸ (m • (⊤ : Submodule R (S →ₗ[R] M))))
      (hx' : x' ∈ (residueRepresentation γ).invariants) (g : G) :
      U.map (ModuleCat.ofHom (γ g)) (residueTensorEquiv e x') = residueTensorEquiv e x' := by
    refine Submodule.Quotient.induction_on _ x' (fun f h ↦ ?_) hx'
    have hf := h g
    change (m • (⊤ : Submodule R (S →ₗ[R] M))).mkQ (γ g f) =
      (m • (⊤ : Submodule R (S →ₗ[R] M))).mkQ f at hf
    change U.map (ModuleCat.ofHom (γ g)) (residueTensorEquiv e (Submodule.Quotient.mk f)) =
      residueTensorEquiv e (Submodule.Quotient.mk f)
    rw [residueTensorEquiv_mk]
    have ht : U.map (ModuleCat.ofHom (γ g)) (e 1 ⊗ₜ[R] f) = e 1 ⊗ₜ[R] γ g f := rfl
    rw [ht, ← residueTensorEquiv_mk e (γ g f)]
    exact (congrArg (residueTensorEquiv e) hf).trans (residueTensorEquiv_mk e f)
  have hz (g : G) : F.map (ModuleCat.ofHom (γ g)) z = z := by
    have h := j.hom.naturality (ModuleCat.ofHom (γ g))
    have ht := congrArg (fun f : F.obj E ⟶ U.obj E ↦ f z) h
    change k (F.map (ModuleCat.ofHom (γ g)) z) = U.map (ModuleCat.ofHom (γ g)) (k z) at ht
    apply k.injective
    rw [ht]
    change U.map (ModuleCat.ofHom (γ g)) (k (k.symm y)) = k (k.symm y)
    rw [LinearEquiv.apply_symm_apply]
    exact hy' x hx g
  have hH : H z ∈ (Representation.linHom α (torRepresentation W 0 ρ)).invariants := by
    intro g
    change Representation.linHom α (moduleFunctorRepresentation F ρ) g (H z) = H z
    exact (moduleFunctorLinearHomEquiv_linHom F α ρ g z).symm.trans (congrArg H (hz g))
  rw [h0, Submodule.mem_bot] at hH
  have hz0 := H.map_eq_zero_iff.mp hH
  have hy0 : y = 0 := k.symm.map_eq_zero_iff.mp hz0
  rw [Submodule.mem_bot]
  exact (residueTensorEquiv e).map_eq_zero_iff.mp hy0

end QtSelection.Geometry.Character
