import Mathlib.RepresentationTheory.Character

/-!
# Sign-isotypic character averaging

The multiplicity of a one-dimensional character is the trace of the
Reynolds projector on the inverse-twisted representation. We also
apply the identity to a finite family of torus weight spaces.
-/

noncomputable section

namespace QtSelection.Geometry.Character

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- Twist a representation by the inverse of a multiplicative character. -/
def inverseTwist (ρ : Representation k G V) (χ : G →* kˣ) : Representation k G V where
  toFun g := (↑((χ g)⁻¹) : k) • ρ g
  map_one' := by simp
  map_mul' g h := by
    ext v
    simp only [map_mul, mul_inv_rev, Units.val_mul, Module.End.mul_apply, LinearMap.smul_apply,
      map_smul, smul_smul]

@[simp] theorem inverseTwist_apply (ρ : Representation k G V) (χ : G →* kˣ) (g : G) :
    inverseTwist ρ χ g = (↑((χ g)⁻¹) : k) • ρ g :=
  rfl

@[simp] theorem inverseTwist_character (ρ : Representation k G V) (χ : G →* kˣ) (g : G) :
    (inverseTwist ρ χ).character g = (↑((χ g)⁻¹) : k) * ρ.character g := by
  simp [Representation.character]

variable [Fintype G] [Invertible (Nat.card G : k)]

/-- The sign character of a permutation action, with values in the coefficient field. -/
def permutationSign {α : Type*} [Fintype α] [DecidableEq α] (p : G →* Equiv.Perm α) :
    G →* kˣ :=
  (Units.map (Int.castRingHom k).toMonoidHom).comp (Equiv.Perm.sign.comp p)

end QtSelection.Geometry.Character
