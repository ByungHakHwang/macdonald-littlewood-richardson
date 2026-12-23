import Mathlib.RepresentationTheory.Basic

/-!
# The scalar character of a stable line
-/

namespace QtSelection.Geometry.Character

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]

/-- A nonzero vector whose orbit lies on its span transforms by a multiplicative character. -/
theorem exists_scalarCharacter_of_stable_vector (ρ : Representation K G V) (v : V)
    (hv : v ≠ 0) (hStable : ∀ g : G, ρ g v ∈ Submodule.span K ({v} : Set V)) :
    ∃ χ : G →* Kˣ, ∀ g : G, ρ g v = (χ g : K) • v := by
  classical
  choose scalar hScalar using fun g : G => Submodule.mem_span_singleton.mp (hStable g)
  let χ₀ : G →* K :=
    { toFun := scalar
      map_one' := by
        apply smul_left_injective K hv
        change scalar 1 • v = (1 : K) • v
        rw [hScalar, map_one, one_smul]
        rfl
      map_mul' := fun g h => by
        apply smul_left_injective K hv
        change scalar (g * h) • v = (scalar g * scalar h) • v
        calc
          scalar (g * h) • v = ρ (g * h) v := hScalar _
          _ = ρ g (ρ h v) := by rw [map_mul]; rfl
          _ = ρ g (scalar h • v) := congrArg (ρ g) (hScalar h).symm
          _ = scalar h • (scalar g • v) := by rw [map_smul, hScalar]
          _ = (scalar g * scalar h) • v := by rw [smul_smul, mul_comm] }
  exact ⟨χ₀.toHomUnits, fun g => (hScalar g).symm⟩

end QtSelection.Geometry.Character
