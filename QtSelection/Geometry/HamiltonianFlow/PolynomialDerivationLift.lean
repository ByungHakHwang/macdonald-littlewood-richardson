import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Lifting derivations through polynomial presentations
-/

namespace QtSelection.Geometry.HamiltonianFlow

variable {K A σ : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- Any derivation of an algebra lifts through a surjective polynomial
presentation by lifting its values on the coordinate functions. -/
theorem exists_polynomialDerivation_lift_of_surjective
    (ρ : MvPolynomial σ K →ₐ[K] A) (hρ : Function.Surjective ρ)
    (d : Derivation K A A) :
    ∃ D : Derivation K (MvPolynomial σ K) (MvPolynomial σ K),
      ∀ p, ρ (D p) = d (ρ p) := by
  classical
  choose f hf using fun i : σ ↦ hρ (d (ρ (MvPolynomial.X i)))
  let D := MvPolynomial.mkDerivation K f
  let : Algebra (MvPolynomial σ K) A := ρ.toRingHom.toAlgebra
  let : IsScalarTower K (MvPolynomial σ K) A := IsScalarTower.of_algHom ρ
  have hDeriv : (Algebra.linearMap (MvPolynomial σ K) A).compDer D =
      d.compAlgebraMap (MvPolynomial σ K) := by
    apply MvPolynomial.derivation_ext
    intro i
    change ρ (D (MvPolynomial.X i)) = d (ρ (MvPolynomial.X i))
    rw [show D (MvPolynomial.X i) = f i from MvPolynomial.mkDerivation_X K f i]
    exact hf i
  exact ⟨D, fun p ↦ DFunLike.congr_fun hDeriv p⟩

/-- A lifted derivation preserves the preimage of every ideal preserved by
the derivation on the presented algebra. -/
theorem polynomialDerivation_preserves_comap (ρ : MvPolynomial σ K →ₐ[K] A)
    {d : Derivation K A A} {D : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hLift : ∀ p, ρ (D p) = d (ρ p)) (J : Ideal A)
    (hStable : ∀ ⦃p⦄, p ∈ J → d p ∈ J) :
    ∀ ⦃p⦄, p ∈ J.comap ρ.toRingHom → D p ∈ J.comap ρ.toRingHom := by
  intro p hp
  change ρ p ∈ J at hp
  change ρ (D p) ∈ J
  rw [hLift]
  exact hStable hp

end QtSelection.Geometry.HamiltonianFlow
