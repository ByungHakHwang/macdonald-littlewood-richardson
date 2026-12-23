import QtSelection.Geometry.HamiltonianFlow.StableIdealFlow
import QtSelection.Geometry.HamiltonianFlow.UnionGraphFlowSmoothness

/-!
# Derivatives of regular observables along the lifted curve
-/

open Filter MvPolynomial Set
open scoped Topology

namespace QtSelection.Geometry.HamiltonianFlow

variable {σ : Type*} [Fintype σ]

/-- The derivative of a polynomial representative of a regular observable
along the lifted flow evaluates the original derivation of the observable. -/
theorem hasDerivAt_polynomialObservable_of_liftedCurve
    {R : Type*} [CommRing R] [Algebra ℂ R]
    (ρ : MvPolynomial σ ℂ →ₐ[ℂ] R) {d : Derivation ℂ R R}
    {D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ)}
    (hLift : ∀ f, ρ (D f) = d (ρ f)) {γ : ℝ → σ → ℂ} {t₀ : ℝ}
    (hγ : HasDerivAt γ (polynomialDerivationVectorField D (γ t₀)) t₀)
    (e : R →ₐ[ℂ] ℂ) (hX : ∀ i, e (ρ (X i)) = γ t₀ i)
    (p : MvPolynomial σ ℂ) :
    HasDerivAt (fun t ↦ eval (γ t) p) (e (d (ρ p))) t₀ := by
  have hDValue : polynomialDerivative p (γ t₀) (polynomialDerivationVectorField D (γ t₀)) =
      eval (γ t₀) (D p) :=
    (congrFun (polynomialEquationValues_derivation_eq_jacobian (fun _ : Unit ↦ p) D (γ t₀)) ()).symm
  have hDeriv := ((hasFDerivAt_polynomialEval p (γ t₀)).restrictScalars ℝ).comp_hasDerivAt t₀ hγ
  change HasDerivAt (fun t ↦ eval (γ t) p)
    (polynomialDerivative p (γ t₀) (polynomialDerivationVectorField D (γ t₀))) t₀ at hDeriv
  rw [hDValue, ← aeval_eq_eval, aeval_eq_composed_of_coordinates ρ e hX, AlgHom.comp_apply, hLift]
    at hDeriv
  exact hDeriv

omit [Fintype σ] in
/-- The polynomial observable agrees with its value at the exact graph
quotient point selected by the finite-type flow. -/
theorem quotientGraphPoint_eval_eq_polynomialObservable
    {S J R : Type} [CommRing R] [Algebra ℂ R]
    (ρ : MvPolynomial S ℂ →ₐ[ℂ] R) (L : Ideal R)
    (q : (MvPolynomial S ℂ ⧸ L.comap ρ.toRingHom) ≃ₐ[ℂ] (R ⧸ L))
    (hq : ∀ f, q (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk L (ρ f))
    (p : J → MvPolynomial S ℂ) (hp : Ideal.span (range p) = L.comap ρ.toRingHom)
    (y : S → ℂ) (hy : polynomialEquationValues p y = 0) (f : MvPolynomial S ℂ) :
    ((polynomialRationalPointOfZero p hp y hy).comp q.symm.toAlgHom)
      (Ideal.Quotient.mk L (ρ f)) = eval y f := by
  change polynomialRationalPointOfZero p hp y hy (q.symm (Ideal.Quotient.mk L (ρ f))) = eval y f
  rw [← hq, q.symm_apply_apply]
  exact congrFun (aeval_eq_eval y) f

/-- For an arbitrary regular observable of the ambient affine chart,
the chosen graph quotient points have the expected evaluation derivative.
The default value at other times is immaterial to this derivative. -/
theorem hasDerivAt_quotientGraphTrajectoryObservable
    {S J R : Type} [Fintype S] [CommRing R] [Algebra ℂ R]
    (ρ : MvPolynomial S ℂ →ₐ[ℂ] R) (hρ : Function.Surjective ρ) (L : Ideal R)
    (q : (MvPolynomial S ℂ ⧸ L.comap ρ.toRingHom) ≃ₐ[ℂ] (R ⧸ L))
    (hq : ∀ f, q (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk L (ρ f))
    (p : J → MvPolynomial S ℂ) (hp : Ideal.span (range p) = L.comap ρ.toRingHom)
    {d : Derivation ℂ R R} {D : Derivation ℂ (MvPolynomial S ℂ) (MvPolynomial S ℂ)}
    (hLift : ∀ f, ρ (D f) = d (ρ f)) {γ : ℝ → S → ℂ} {t₀ : ℝ}
    (hγ : HasDerivAt γ (polynomialDerivationVectorField D (γ t₀)) t₀)
    (hZero : ∀ᶠ t in 𝓝 t₀, polynomialEquationValues p (γ t) = 0)
    (e : (R ⧸ L) →ₐ[ℂ] ℂ) (hX : ∀ i, e (Ideal.Quotient.mk L (ρ (X i))) = γ t₀ i)
    (a : R) [DecidablePred fun t : ℝ ↦ polynomialEquationValues p (γ t) = 0] :
    HasDerivAt (fun t ↦ if hy : polynomialEquationValues p (γ t) = 0 then
      ((polynomialRationalPointOfZero p hp (γ t) hy).comp q.symm.toAlgHom)
        (Ideal.Quotient.mk L a) else e (Ideal.Quotient.mk L a))
      (e (Ideal.Quotient.mk L (d a))) t₀ := by
  obtain ⟨u, rfl⟩ := hρ a
  have hDeriv := hasDerivAt_polynomialObservable_of_liftedCurve ρ hLift hγ
    (e.comp (Ideal.Quotient.mkₐ ℂ L)) hX u
  apply hDeriv.congr_of_eventuallyEq
  filter_upwards [hZero] with t ht
  rw [dite_eq_left ht]
  exact quotientGraphPoint_eval_eq_polynomialObservable ρ L q hq p hp (γ t) ht u

end QtSelection.Geometry.HamiltonianFlow
