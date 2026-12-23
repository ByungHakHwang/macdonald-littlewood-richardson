import QtSelection.Geometry.SignIdeal

/-!
# The annihilator of the framed sign section in the ordered quotient
-/

namespace QtSelection.Geometry.SignIdeal

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- In the quotient, the framed sign generator vanishes after multiplication
by exactly the scalars in the projected ideal. -/
theorem mem_projectedIdeal_iff_smul_mem (p : A →ₗ[R] R) (K : Ideal A) {ℓ : A}
    (hℓ : p ℓ = 1) (hStable : ∀ a ∈ K, p a • ℓ ∈ K) (r : R) :
    r ∈ projectedIdeal p K ↔ r • ℓ ∈ K := by
  constructor
  · let f : R →ₗ[R] A := LinearMap.toSpanSingleton R A ℓ
    let J : Ideal R := Submodule.comap f (K.restrictScalars R)
    have hJ : projectedIdeal p K ≤ J := by
      apply Ideal.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      exact hStable a ha
    exact fun hr ↦ hJ hr
  · intro hr
    have hp := mem_projectedIdeal p hr
    rwa [map_smul, hℓ, smul_eq_mul, mul_one] at hp

end QtSelection.Geometry.SignIdeal
