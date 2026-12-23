import Mathlib.RepresentationTheory.Basic

/-!
# Pullback eigenrelations on a summand of a representation

A nonzero linear functional has a nonzero restriction to some summand
of an equivariant direct sum. Restriction preserves each pullback
eigenrelation for the monoid action.
-/

noncomputable section

open scoped MonoidAlgebra

namespace QtSelection.LR.Horn

variable {K G V ι : Type*} [Field K] [Monoid G] [AddCommGroup V] [Module K V]
variable {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

/-- Restrict a nonzero dual vector to an identified summand, retaining
all of its pullback eigenrelations. -/
theorem exists_dual_component_of_asModule_dfinsupp_equiv
    (ρ : Representation K G V) (τ : ∀ i, Representation K G (W i))
    (e : (Π₀ i, (τ i).asModule) ≃ₗ[K[G]] ρ.asModule) (f : Module.Dual K V) (hf : f ≠ 0) :
    ∃ i, ∃ q : Module.Dual K (W i), q ≠ 0 ∧
      ∀ (g : G) (c : K), (∀ v, f (ρ g v) = c * f v) → ∀ w, q (τ i g w) = c * q w := by
  classical
  let d := (DFinsupp.mapRange.linearEquiv fun i ↦ (τ i).asModuleEquiv.symm).trans
    ((e.restrictScalars K).trans ρ.asModuleEquiv)
  let q (i : ι) : Module.Dual K (W i) := f.comp (d.toLinearMap.comp (DFinsupp.lsingle i))
  have hExists : ∃ i, q i ≠ 0 := by
    by_contra! h
    apply hf
    have h₀ : f.comp d.toLinearMap = 0 := by
      apply DFinsupp.lhom_ext
      intro i x
      exact LinearMap.congr_fun (h i) x
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := d.surjective v
    exact LinearMap.congr_fun h₀ x
  obtain ⟨i,hi⟩ := hExists
  refine ⟨i,q i,hi,fun g c h w ↦ ?_⟩
  have hd : d (DFinsupp.single i (τ i g w)) = ρ g (d (DFinsupp.single i w)) := by
    simp only [d, LinearEquiv.trans_apply, DFinsupp.mapRange.linearEquiv_apply,
      DFinsupp.mapRange_single, LinearEquiv.restrictScalars_apply, (τ i).asModuleEquiv_symm_map_rho]
    rw [DFinsupp.single_smul, e.map_smul, ρ.asModuleEquiv_map_smul, ρ.asAlgebraHom_of]
  change f (d (DFinsupp.single i (τ i g w))) = c * f (d (DFinsupp.single i w))
  rw [hd, h]

end QtSelection.LR.Horn
