import QtSelection.Geometry.Character.ResidueInvariants
import QtSelection.Geometry.Character.LeftDerivedLinear

/-!
# Transporting invariant vanishing to Tor

An additive linear functor commutes with applying the averaging map.
For the left derived tensor functors this carries the residue criterion
to invariants on every Tor module.
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

namespace QtSelection.Geometry.Character

universe u

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
variable {G : Type u} [Group G]

/-- Transport a group action through a functor between categories of modules. -/
def moduleFunctorRepresentation (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R)
    (ρ : Representation R G M) : Representation R G (F.obj (ModuleCat.of R M)) :=
  (ModuleCat.endRingEquiv _).toMonoidHom.comp
    ((F.mapEnd _).comp ((ModuleCat.endRingEquiv _).symm.toMonoidHom.comp ρ))

@[simp]
theorem moduleFunctorRepresentation_apply (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R)
    (ρ : Representation R G M) (g : G) :
    moduleFunctorRepresentation F ρ g = (F.map (ModuleCat.ofHom (ρ g))).hom :=
  rfl

variable [Fintype G] [Invertible (Fintype.card G : R)]

/-- A linear additive module functor commutes with the averaging projector. -/
theorem moduleFunctor_map_averageMap (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R)
    [F.Additive] [F.Linear R] (ρ : Representation R G M) :
    (F.map (ModuleCat.ofHom ρ.averageMap)).hom = (moduleFunctorRepresentation F ρ).averageMap := by
  have h : ModuleCat.ofHom ρ.averageMap =
      ⅟(Fintype.card G : R) • ∑ g, ModuleCat.ofHom (ρ g) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [averageMap_apply_sum, ModuleCat.hom_ofHom, ModuleCat.hom_smul,
      ModuleCat.hom_sum, LinearMap.smul_apply, LinearMap.sum_apply]
  rw [h, Functor.map_smul, Functor.map_sum]
  apply LinearMap.ext
  intro x
  simp only [averageMap_apply_sum, ModuleCat.hom_smul, ModuleCat.hom_sum,
    LinearMap.smul_apply, LinearMap.sum_apply, moduleFunctorRepresentation_apply]

/-- The natural group action on the left derived tensor product. -/
def torRepresentation (W : ModuleCat.{u} R) (p : ℕ) (ρ : Representation R G M) :
    Representation R G (((Tor (ModuleCat.{u} R) p).obj W).obj (ModuleCat.of R M)) :=
  moduleFunctorRepresentation ((Tor (ModuleCat.{u} R) p).obj W) ρ

/-- Vanishing of residue invariants forces the invariants of all the induced
Tor representations to vanish. -/
theorem torRepresentation_invariants_eq_bot_of_residue_invariants_eq_bot [IsLocalRing R]
    [Module.Finite R M] (ρ : Representation R G M)
    (h : (residueRepresentation ρ).invariants = ⊥) (W : ModuleCat.{u} R) (p : ℕ) :
    (torRepresentation W p ρ).invariants = ⊥ := by
  let F := (Tor (ModuleCat.{u} R) p).obj W
  let U := (tensoringLeft (ModuleCat.{u} R)).obj W
  let _ : F.Additive := leftDerived_additive U p
  let _ : F.Linear R := leftDerived_linear R U p
  have hProjector := averageMap_eq_zero_of_residue_invariants_zero ρ h
  have hTor := moduleFunctor_map_averageMap F ρ
  rw [hProjector, ModuleCat.ofHom_zero, Functor.map_zero, ModuleCat.hom_zero] at hTor
  apply eq_bot_iff.mpr
  intro x hx
  have hx' := (torRepresentation W p ρ).averageMap_id x hx
  change (moduleFunctorRepresentation F ρ).averageMap x = x at hx'
  rw [← hTor, LinearMap.zero_apply] at hx'
  rw [← hx']
  exact Submodule.zero_mem _

end QtSelection.Geometry.Character
