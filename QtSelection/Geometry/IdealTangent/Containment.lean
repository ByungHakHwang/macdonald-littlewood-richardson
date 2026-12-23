import QtSelection.Geometry.IdealTangent.AffineFamily

/-!
# The first-order equation for nested ideals

For contained ideals, the two deformation maps must agree on the smaller
ideal after reducing both values to the smaller quotient.
-/

noncomputable section

open TrivSqZeroExt

namespace QtSelection.Geometry

section Ideals

variable {B : Type*} [CommRing B] {I J : Ideal B}

/-- The difference between quotient and restriction of the two tangent maps. -/
def containmentTangentDifference (h : J ≤ I) :
    ((I →ₗ[B] B ⧸ I) × (J →ₗ[B] B ⧸ J)) →ₗ[B] (J →ₗ[B] B ⧸ I) :=
  LinearMap.compRight B (Ideal.Quotient.factorₐ B h).toLinearMap ∘ₗ LinearMap.snd B _ _ -
    LinearMap.lcomp B (B ⧸ I) (Submodule.inclusion h) ∘ₗ LinearMap.fst B _ _

@[simp]
theorem containmentTangentDifference_apply (h : J ≤ I)
    (p : (I →ₗ[B] B ⧸ I) × (J →ₗ[B] B ⧸ J)) (x : J) :
    containmentTangentDifference h p x =
      Ideal.Quotient.factorₐ B h (p.2 x) - p.1 ⟨x.val, h x.prop⟩ := rfl

end Ideals

namespace AffineFamily

open DualPolynomial

variable {σ K : Type*} [Field K] {n m : ℕ}
variable {F : AffineFamily σ K n} {G : AffineFamily σ K m}

local notation "B" => MvPolynomial σ K

end AffineFamily
end QtSelection.Geometry
