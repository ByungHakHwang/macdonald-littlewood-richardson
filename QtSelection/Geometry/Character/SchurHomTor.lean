import QtSelection.Geometry.Character.ModuleFunctorLinearHom

/-!
# From vanishing relative Hom to vanishing Hom into Tor

The Hom action from a finite free test representation commutes with an
additive linear functor. The residue test for averaging therefore applies
to every Tor group of the underlying finite representation.
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

namespace QtSelection.Geometry.Character

universe u

variable {R S G : Type u} [CommRing R] [AddCommGroup S] [Module R S]
  [Module.Free R S] [Module.Finite R S] [Group G]
variable {M : ModuleCat.{u} R}

/-- The Hom comparison for a module functor intertwines the conjugation action. -/
theorem moduleFunctorLinearHomEquiv_linHom
    (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive] [F.Linear R]
    (α : Representation R G S) (ρ : Representation R G M) (g : G)
    (x : F.obj (ModuleCat.of R (S →ₗ[R] M))) :
    moduleFunctorLinearHomEquiv F (moduleFunctorRepresentation F (Representation.linHom α ρ) g x) =
      Representation.linHom α (moduleFunctorRepresentation F ρ) g
        (moduleFunctorLinearHomEquiv F x) := by
  ext s
  let p : S →ₗ[R] S := α g⁻¹
  let q : M ⟶ M := ModuleCat.ofHom (ρ g)
  have h : ModuleCat.ofHom ((Representation.linHom α ρ) g) = moduleHomComp p q := rfl
  simp only [moduleFunctorRepresentation_apply, Representation.linHom_apply,
    LinearMap.comp_apply]
  change moduleFunctorLinearHomEquiv F (F.map (ModuleCat.ofHom ((Representation.linHom α ρ) g)) x) s =
    F.map q (moduleFunctorLinearHomEquiv F x (p s))
  rw [h]
  exact moduleFunctorLinearHomEquiv_natural F p q x s

variable [IsLocalRing R] [Fintype G] [Invertible (Fintype.card G : R)]

/-- If the relative Hom has no invariant vector in its reduction, then
there are no equivariant Hom vectors into any derived tensor group. -/
theorem torRepresentation_linHom_invariants_eq_bot_of_residue_linHom_invariants_eq_bot
    (α : Representation R G S) (ρ : Representation R G M) [Module.Finite R (S →ₗ[R] M)]
    (h : (residueRepresentation (Representation.linHom α ρ)).invariants = ⊥)
    (W : ModuleCat.{u} R) (p : ℕ) :
    (Representation.linHom α (torRepresentation W p ρ)).invariants = ⊥ := by
  let F := (Tor (ModuleCat.{u} R) p).obj W
  let U := (tensoringLeft (ModuleCat.{u} R)).obj W
  let _ : F.Additive := leftDerived_additive U p
  let _ : F.Linear R := leftDerived_linear R U p
  let e := moduleFunctorLinearHomEquiv (S := S) (M := M) F
  have hTor := torRepresentation_invariants_eq_bot_of_residue_invariants_eq_bot
    (Representation.linHom α ρ) h W p
  apply eq_bot_iff.mpr
  intro x hx
  have hx' : e.symm x ∈ (torRepresentation W p (Representation.linHom α ρ)).invariants := by
    intro g
    apply e.injective
    change e (moduleFunctorRepresentation F (Representation.linHom α ρ) g (e.symm x)) = e (e.symm x)
    rw [moduleFunctorLinearHomEquiv_linHom, LinearEquiv.apply_symm_apply]
    exact hx g
  rw [hTor, Submodule.mem_bot] at hx'
  rw [Submodule.mem_bot]
  exact e.symm.map_eq_zero_iff.mp hx'

end QtSelection.Geometry.Character
