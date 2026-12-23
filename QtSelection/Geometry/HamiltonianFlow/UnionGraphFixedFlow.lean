import QtSelection.Geometry.HamiltonianFlow.StableIdealFlow
import QtSelection.Geometry.HamiltonianFlow.UnionGraphFlowSmoothness

/-!
# Fixed-point preservation on the original affine graph quotient
-/

open Filter MvPolynomial Set
open scoped Topology

namespace QtSelection.Geometry.HamiltonianFlow

variable {σ J R : Type} [Fintype σ] [CommRing R] [Algebra ℂ R]

/-- A trajectory through a fixed graph point gives fixed points in the
original affine quotient after passing through a polynomial presentation. -/
theorem eventually_fixed_of_quotientGraphCurve {ι : Type*}
    (ρ : MvPolynomial σ ℂ →ₐ[ℂ] R) (hρ : Function.Surjective ρ)
    (L : Ideal R) (q : (MvPolynomial σ ℂ ⧸ L.comap ρ.toRingHom) ≃ₐ[ℂ] (R ⧸ L))
    (hq : ∀ f, q (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk L (ρ f))
    (p : J → MvPolynomial σ ℂ) (hp : Ideal.span (range p) = L.comap ρ.toRingHom)
    (τ : ι → R ≃ₐ[ℂ] R) {d : Derivation ℂ R R}
    (hStable : ∀ ⦃a⦄, a ∈ automorphismFamilyFixedIdeal τ → d a ∈ automorphismFamilyFixedIdeal τ)
    {D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ)}
    (hLift : ∀ f, ρ (D f) = d (ρ f)) {γ : ℝ → σ → ℂ} {t₀ : ℝ}
    (hγ : IsIntegralCurveAt γ (fun _ ↦ polynomialDerivationVectorField D) t₀)
    (e : (R ⧸ L) →ₐ[ℂ] ℂ)
    (hX₀ : γ t₀ = fun i ↦ e (Ideal.Quotient.mk L (ρ (X i))))
    (hFixed₀ : ∀ i a, e (Ideal.Quotient.mk L (τ i a)) = e (Ideal.Quotient.mk L a)) :
    ∀ᶠ t in 𝓝 t₀, ∀ hy : polynomialEquationValues p (γ t) = 0,
      let e' := (polynomialRationalPointOfZero p hp (γ t) hy).comp q.symm.toAlgHom
      ∀ i a, e' (Ideal.Quotient.mk L (τ i a)) = e' (Ideal.Quotient.mk L a) := by
  have hEvent := eventually_fixed_of_liftedPolynomialCurve ρ hρ τ hStable hLift hγ
    (e.comp (Ideal.Quotient.mkₐ ℂ L)) (fun i ↦ congrFun hX₀.symm i) hFixed₀
  filter_upwards [hEvent] with t ht
  intro hy
  let y := polynomialRationalPointOfZero p hp (γ t) hy
  let e' := y.comp q.symm.toAlgHom
  have hX (i : σ) : (e'.comp (Ideal.Quotient.mkₐ ℂ L)) (ρ (X i)) = γ t i := by
    change y (q.symm (Ideal.Quotient.mk L (ρ (X i)))) = γ t i
    rw [← hq, q.symm_apply_apply]
    exact polynomialRationalPointOfZero_X p hp (γ t) hy i
  exact ht (e'.comp (Ideal.Quotient.mkₐ ℂ L)) hX

end QtSelection.Geometry.HamiltonianFlow
