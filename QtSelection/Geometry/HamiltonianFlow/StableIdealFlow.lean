import QtSelection.Geometry.HamiltonianFlow.AutomorphismFixedIdeal
import QtSelection.Geometry.HamiltonianFlow.PolynomialAnalyticFlow

/-!
# Preservation of extra stable ideals along the same integral curve
-/

open Filter MvPolynomial Set
open scoped Topology

namespace QtSelection.Geometry.HamiltonianFlow

variable {σ : Type*} [Fintype σ]

/-- Every integral curve of the evaluated polynomial derivation preserves
the zero locus of every additional stable ideal locally in time. -/
theorem eventually_eval_eq_zero_of_polynomialDerivation_stableIdeal
    (I : Ideal (MvPolynomial σ ℂ)) (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (hStable : ∀ ⦃f⦄, f ∈ I → D f ∈ I) {γ : ℝ → σ → ℂ} {t₀ : ℝ}
    (hγ : IsIntegralCurveAt γ (fun _ ↦ polynomialDerivationVectorField D) t₀)
    (hZero : ∀ f ∈ I, eval (γ t₀) f = 0) :
    ∀ᶠ t in 𝓝 t₀, ∀ f ∈ I, eval (γ t) f = 0 := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  let p : s → MvPolynomial σ ℂ := Subtype.val
  have hp : Ideal.span (range p) = I := by
    rw [show range p = (s : Set (MvPolynomial σ ℂ)) from Subtype.range_coe_subtype]
    exact hs
  have hEqZero (x : σ → ℂ) :
      polynomialEquationValues p x = 0 ↔ ∀ f ∈ I, eval x f = 0 := by
    change (fun i ↦ eval x (p i)) = 0 ↔ I ≤ RingHom.ker (eval x)
    rw [← span_range_le_eval_ker_iff, hp]
  obtain ⟨A, hA, hEq⟩ := exists_continuousEquationOperators_of_polynomialIdeal p
    (fun i ↦ D (p i)) (fun i ↦ hp.symm ▸ hStable (hp ▸ Ideal.subset_span (mem_range_self i)))
  let restrict := ContinuousLinearMap.restrictScalarsL ℂ (s → ℂ) (s → ℂ) ℝ ℝ
  have hEventually :=
    integralCurveAt_eq_zero_eventually (Dg := fun z ↦ (polynomialJacobianDerivative p z).restrictScalars ℝ)
      (A := restrict ∘ A) hγ (Eventually.of_forall fun z ↦
        ⟨(hasFDerivAt_polynomialEquationList p z).restrictScalars ℝ,
          (polynomialEquationValues_derivation_eq_jacobian p D z).symm.trans (hEq z)⟩)
      (restrict.continuous.comp hA).continuousAt ((hEqZero _).mpr hZero)
  exact hEventually.mono fun t ht ↦ (hEqZero (γ t)).mp ht

omit [Fintype σ] in
/-- Evaluation at the presented coordinate values agrees with the original
affine point composed with the presentation. -/
theorem aeval_eq_composed_of_coordinates {R : Type*} [CommRing R] [Algebra ℂ R]
    (ρ : MvPolynomial σ ℂ →ₐ[ℂ] R) (e : R →ₐ[ℂ] ℂ) {x : σ → ℂ}
    (hX : ∀ i, e (ρ (X i)) = x i) : aeval x = e.comp ρ := by
  ext i
  simpa only [aeval_X, AlgHom.comp_apply] using (hX i).symm

/-- If an affine point is fixed by an automorphism family whose fixed ideal
is stable, the points of the presented affine scheme reached by the same
integral curve remain fixed. -/
theorem eventually_fixed_of_liftedPolynomialCurve
    {R ι : Type*} [CommRing R] [Algebra ℂ R]
    (ρ : MvPolynomial σ ℂ →ₐ[ℂ] R) (hρ : Function.Surjective ρ)
    (τ : ι → R ≃ₐ[ℂ] R) {d : Derivation ℂ R R}
    (hStable : ∀ ⦃a⦄, a ∈ automorphismFamilyFixedIdeal τ → d a ∈ automorphismFamilyFixedIdeal τ)
    {D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ)}
    (hLift : ∀ f, ρ (D f) = d (ρ f)) {γ : ℝ → σ → ℂ} {t₀ : ℝ}
    (hγ : IsIntegralCurveAt γ (fun _ ↦ polynomialDerivationVectorField D) t₀)
    (e₀ : R →ₐ[ℂ] ℂ) (hX₀ : ∀ i, e₀ (ρ (X i)) = γ t₀ i)
    (hFixed₀ : ∀ i a, e₀ (τ i a) = e₀ a) :
    ∀ᶠ t in 𝓝 t₀, ∀ e : R →ₐ[ℂ] ℂ, (∀ i, e (ρ (X i)) = γ t i) →
      ∀ i a, e (τ i a) = e a := by
  let I := automorphismFamilyFixedIdeal τ
  have hKer₀ : I ≤ RingHom.ker e₀.toRingHom :=
    (automorphismFamilyFixedIdeal_le_ker_iff τ e₀).mpr hFixed₀
  have hZ₀ : ∀ f ∈ I.comap ρ.toRingHom, eval (γ t₀) f = 0 := by
    intro f hf
    rw [← aeval_eq_eval, aeval_eq_composed_of_coordinates ρ e₀ hX₀]
    exact hKer₀ hf
  have hEventual := eventually_eval_eq_zero_of_polynomialDerivation_stableIdeal
    (I.comap ρ.toRingHom) D (polynomialDerivation_preserves_comap ρ hLift I hStable) hγ hZ₀
  filter_upwards [hEventual] with t ht
  intro e hX
  apply (automorphismFamilyFixedIdeal_le_ker_iff τ e).mp
  intro a ha
  obtain ⟨f, rfl⟩ := hρ a
  have hZero := ht f ha
  rwa [← aeval_eq_eval, aeval_eq_composed_of_coordinates ρ e hX] at hZero

end QtSelection.Geometry.HamiltonianFlow
