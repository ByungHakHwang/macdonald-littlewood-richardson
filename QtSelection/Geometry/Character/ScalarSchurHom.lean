import QtSelection.Geometry.Character.ResidueLinearHom

/-!
# Schur Hom tests through extension and restriction of scalars
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Character

universe u

section Transport

variable {R G S V W : Type u} [CommRing R] [Group G]
  [AddCommGroup S] [Module R S] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- An equivariant linear isomorphism of targets preserves the absence of
intertwining maps from a fixed test representation. -/
theorem linHom_invariants_eq_bot_iff_of_equiv (α : Representation R G S)
    (ρ : Representation R G V) (τ : Representation R G W) (e : V ≃ₗ[R] W)
    (he : ∀ g v, e (ρ g v) = τ g (e v)) :
    (Representation.linHom α ρ).invariants = ⊥ ↔ (Representation.linHom α τ).invariants = ⊥ := by
  have transfer {V' W' : Type u} [AddCommGroup V'] [Module R V'] [AddCommGroup W'] [Module R W']
      (ρ' : Representation R G V') (τ' : Representation R G W') (e' : V' ≃ₗ[R] W')
      (h' : ∀ g v, e' (ρ' g v) = τ' g (e' v))
      (hW : (Representation.linHom α τ').invariants = ⊥) :
      (Representation.linHom α ρ').invariants = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    let g := e'.toLinearMap.comp f
    have hg : g ∈ (Representation.linHom α τ').invariants := by
      intro σ
      apply LinearMap.ext
      intro s
      change τ' σ (e' (f (α σ⁻¹ s))) = e' (f s)
      rw [← h']
      exact congrArg e' (DFunLike.congr_fun (hf σ) s)
    rw [hW, Submodule.mem_bot] at hg
    rw [Submodule.mem_bot]
    ext s
    apply e'.injective
    simpa only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply, map_zero] using
      (DFunLike.congr_fun hg s)
  refine ⟨transfer τ ρ e.symm ?_, transfer ρ τ e he⟩
  intro g w
  apply e.injective
  simp only [LinearEquiv.apply_symm_apply, he]

end Transport

section Extension

variable {K R G U V : Type u} [CommRing K] [CommRing R] [Algebra K R] [Group G]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower K R V]

private theorem extendScalarLinearHomEquiv_tmul (f : U →ₗ[K] V) (r : R) (u : U) :
    extendScalarLinearHomEquiv (C := R) V f (r ⊗ₜ[K] u) = r • f u := rfl

private theorem extendScalarLinearHomEquiv_linHom (α : Representation K G U)
    (ρ : Representation K G V) (τ : Representation R G V)
    (h : ∀ g v, ρ g v = τ g v) (g : G) (f : U →ₗ[K] V) :
    extendScalarLinearHomEquiv (C := R) V (Representation.linHom α ρ g f) =
      Representation.linHom (tensorRepresentation U R α) τ g
        (extendScalarLinearHomEquiv (C := R) V f) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro r u
  simp only [Representation.linHom_apply, LinearMap.comp_apply, tensorRepresentation_tmul,
    extendScalarLinearHomEquiv_tmul, map_smul, h]

/-- Extension of the test commutes with equivariant Hom into a module whose
original scalar action agrees with restriction from the larger ring. -/
theorem linHomExtended_invariants_eq_bot_iff
    (α : Representation K G U) (ρ : Representation K G V) (τ : Representation R G V)
    (h : ∀ g v, ρ g v = τ g v) :
    (Representation.linHom (tensorRepresentation U R α) τ).invariants = ⊥ ↔
      (Representation.linHom α ρ).invariants = ⊥ := by
  let e := extendScalarLinearHomEquiv (S := U) (R := K) (C := R) V
  constructor
  · intro hi
    apply eq_bot_iff.mpr
    intro x hx
    have he : e x ∈ (Representation.linHom (tensorRepresentation U R α) τ).invariants := by
      intro g
      exact (extendScalarLinearHomEquiv_linHom α ρ τ h g x).symm.trans (congrArg e (hx g))
    rw [hi, Submodule.mem_bot] at he
    rw [Submodule.mem_bot]
    exact e.map_eq_zero_iff.mp he
  · intro hi
    apply eq_bot_iff.mpr
    intro x hx
    have he : e.symm x ∈ (Representation.linHom α ρ).invariants := by
      intro g
      apply e.injective
      have hh := extendScalarLinearHomEquiv_linHom α ρ τ h g (e.symm x)
      change e (Representation.linHom α ρ g (e.symm x)) =
        Representation.linHom (tensorRepresentation U R α) τ g (e (e.symm x)) at hh
      rw [e.apply_symm_apply] at hh ⊢
      exact hh.trans (hx g)
    rw [hi, Submodule.mem_bot] at he
    rw [Submodule.mem_bot]
    exact e.symm.map_eq_zero_iff.mp he

end Extension

end QtSelection.Geometry.Character
