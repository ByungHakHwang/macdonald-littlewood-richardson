import QtSelection.Geometry.Character.ProjectorNakayama
import Mathlib.RepresentationTheory.Invariants

/-!
# Invariants of a finite representation at a local ring

Reduction to the residue module commutes with the averaging projector.
Vanishing of the residue invariants therefore forces the averaging map
to vanish before reducing and on its derived tensor products.
-/

noncomputable section

open CategoryTheory

namespace QtSelection.Geometry.Character

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "P" => IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)
set_option hygiene true

variable {R M : Type u} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
variable {G : Type u} [Group G]

private theorem endomorphism_preserves_residue (f : M →ₗ[R] M) :
    ∀ x ∈ P, f x ∈ P := by
  have h : (P).map f ≤ P := by
    rw [Submodule.map_smul'', Submodule.map_top]
    exact smul_mono_right _ le_top
  exact fun x hx ↦ h (Submodule.mem_map_of_mem hx)

/-- The group action on the module modulo the maximal ideal. -/
def residueRepresentation (ρ : Representation R G M) : Representation R G (M ⧸ P) :=
  ρ.quotient P fun g ↦ endomorphism_preserves_residue (ρ g)

@[simp]
theorem residueRepresentation_mkQ (ρ : Representation R G M) (g : G) (x : M) :
    residueRepresentation ρ g ((P).mkQ x) = (P).mkQ (ρ g x) :=
  rfl

variable [Fintype G] [Invertible (Fintype.card G : R)]

omit [IsLocalRing R] in
theorem averageMap_apply_sum {V : Type u} [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) (v : V) :
    ρ.averageMap v = ⅟(Fintype.card G : R) • ∑ g, ρ g v := by
  simp [Representation.averageMap, GroupAlgebra.average, map_sum,
    LinearMap.sum_apply, LinearMap.smul_apply]

theorem averageMap_mkQ (ρ : Representation R G M) (x : M) :
    (P).mkQ (ρ.averageMap x) = (residueRepresentation ρ).averageMap ((P).mkQ x) := by
  simp only [averageMap_apply_sum, map_smul, map_sum, residueRepresentation_mkQ]

omit [IsLocalRing R] in
private theorem averageMap_idempotent (ρ : Representation R G M) :
    ρ.averageMap.comp ρ.averageMap = ρ.averageMap := by
  apply LinearMap.ext
  intro x
  exact ρ.averageMap_id _ (ρ.averageMap_invariant x)

variable [Module.Finite R M]

/-- When there are no invariants modulo the maximal ideal, the averaging
projector of the original finite module is zero. -/
theorem averageMap_eq_zero_of_residue_invariants_zero (ρ : Representation R G M)
    (h : (residueRepresentation ρ).invariants = ⊥) : ρ.averageMap = 0 := by
  apply idempotent_eq_zero_of_residue_zero ρ.averageMap (averageMap_idempotent ρ)
  intro x
  rw [averageMap_mkQ]
  have hMem := (residueRepresentation ρ).averageMap_invariant ((P).mkQ x)
  rwa [h, Submodule.mem_bot] at hMem

end QtSelection.Geometry.Character
