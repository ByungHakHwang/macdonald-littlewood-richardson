import QtSelection.LR.Horn.Spectra.DirectSumCharacter
import Mathlib.RepresentationTheory.Basic

/-!
# Character of a decomposed monoid representation

An equivariant direct sum decomposition gives a sum of traces. This
translates monoid algebra linear equivalences back to the original
representation and the action of each monoid element.
-/

noncomputable section

open scoped MonoidAlgebra

namespace QtSelection.LR.Horn

variable {K G V : Type*} [Field K] [Monoid G] [AddCommGroup V] [Module K V]
variable {ι : Type*} [Fintype ι]
variable {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

/-- An isomorphism of monoid algebra modules preserves every trace. -/
theorem trace_eq_of_asModule_linearEquiv {U : Type*} [AddCommGroup U] [Module K U]
    (ρ : Representation K G V) (τ : Representation K G U) (e : ρ.asModule ≃ₗ[K[G]] τ.asModule)
    (g : G) : LinearMap.trace K V (ρ g) = LinearMap.trace K U (τ g) := by
  let f : V ≃ₗ[K] U := ρ.asModuleEquiv.symm.trans ((e.restrictScalars K).trans τ.asModuleEquiv)
  have h (x : V) : f (ρ g x) = τ g (f x) := by
    dsimp only [f, LinearEquiv.trans_apply]
    rw [ρ.asModuleEquiv_symm_map_rho, LinearEquiv.restrictScalars_apply, map_smul,
      τ.asModuleEquiv_map_smul, τ.asAlgebraHom_of]
    rfl
  have hconj : f.conj (ρ g) = τ g := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := f.surjective y
    change f (ρ g (f.symm (f x))) = τ g (f x)
    rw [f.symm_apply_apply, h]
  rw [← hconj, LinearMap.trace_conj']

/-- The trace equals the sum over any actual finite equivariant
decomposition with identified summand actions. -/
theorem trace_eq_sum_of_asModule_dfinsupp_equiv [∀ i, FiniteDimensional K (W i)]
    (ρ : Representation K G V) (τ : ∀ i, Representation K G (W i))
    (e : (Π₀ i, (τ i).asModule) ≃ₗ[K[G]] ρ.asModule) (g : G) :
    LinearMap.trace K V (ρ g) = ∑ i, LinearMap.trace K (W i) (τ i g) := by
  classical
  let f := (DFinsupp.mapRange.linearEquiv fun i ↦ (τ i).asModuleEquiv.symm).trans
    ((e.restrictScalars K).trans ρ.asModuleEquiv)
  refine trace_eq_sum_of_dfinsupp_equiv f (ρ g) (fun i ↦ τ i g) ?_
  intro i x
  have h (y : ρ.asModule) : ρ g (ρ.asModuleEquiv y) =
      ρ.asModuleEquiv (MonoidAlgebra.of K G g • y) := by
    rw [ρ.asModuleEquiv_map_smul, ρ.asAlgebraHom_of]
  simp only [f, LinearEquiv.trans_apply, DFinsupp.mapRange.linearEquiv_apply,
    DFinsupp.mapRange_single, LinearEquiv.restrictScalars_apply, h, (τ i).asModuleEquiv_symm_map_rho]
  rw [← e.map_smul, DFinsupp.single_smul]

end QtSelection.LR.Horn
