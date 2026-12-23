import QtSelection.Geometry.HamiltonianFlow.PolynomialAnalyticFlow
import QtSelection.Geometry.HamiltonianFlow.UnionGraphFlowSmoothness

/-!
# Algebraic derivations generate analytic flows on union-graph charts
-/

open AlgebraicGeometry CategoryTheory Filter Metric Set
open scoped Topology

namespace QtSelection.Geometry.HamiltonianFlow

open MonomialChart.Atlas

variable {σ J : Type} [Fintype σ] [Fintype J]
variable {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "Y" => globalUnionGraphClosure ℂ hn hm h
local notation "base" => globalUnionGraphClosureToBase ℂ hn hm h

/-- A derivation of the affine ambient ring preserving the graph ideal
lifts to polynomial coordinate space. Its analytic flow preserves both
the reduced graph and its native algebraic smooth locus. -/
theorem exists_analyticFlow_preserving_unionGraph_smoothLocus_of_presentedDerivation
    {R : Type*} [CommRing R] [Algebra ℂ R]
    (ρ : MvPolynomial σ ℂ →ₐ[ℂ] R) (hρ : Function.Surjective ρ)
    (L : Ideal R) (d : Derivation ℂ R R) (hStable : ∀ ⦃a⦄, a ∈ L → d a ∈ L)
    {I : Ideal (MvPolynomial σ ℂ)} (hI : I = L.comap ρ.toRingHom)
    (c : Spec (CommRingCat.of (MvPolynomial σ ℂ ⧸ I)) ⟶ Y) [IsOpenImmersion c]
    (hc : c ≫ base = Spec.algebraMap ℂ (MvPolynomial σ ℂ ⧸ I))
    (p : J → MvPolynomial σ ℂ) (hp : Ideal.span (range p) = I)
    (e : (MvPolynomial σ ℂ ⧸ I) →ₐ[ℂ] ℂ) :
    let x : σ → ℂ := fun i ↦ e (Ideal.Quotient.mk I (MvPolynomial.X i))
    let g : (σ → ℂ) → J → ℂ := polynomialEquationValues p
    ∃ D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ),
      (∀ f, ρ (D f) = d (ρ f)) ∧
      ∃ (φ : (σ → ℂ) × ℝ → (σ → ℂ)) (r : ℝ), 0 < r ∧
        ContinuousOn φ (ball x r ×ˢ Ioo (-r) r) ∧
        (∀ t ∈ Ioo (-r) r, AnalyticOnNhd ℂ (fun z ↦ φ (z, t)) (ball x r)) ∧
        (∀ z ∈ ball x r, φ (z, 0) = z ∧ ∀ t ∈ Ioo (-r) r,
          HasDerivAt (fun s ↦ φ (z, s)) (polynomialDerivationVectorField D (φ (z, t))) t ∧
          (g (φ (z, t)) = 0 ↔ g z = 0) ∧ φ (φ (z, t), -t) = z) ∧
        (∀ t ∈ Ioo (-r) r, ∃ hy : g (φ (x, t)) = 0,
          c (rationalPrime (polynomialRationalPointOfZero p hp (φ (x, t)) hy)) ∈ (base).smoothLocus ↔
            c (rationalPrime e) ∈ (base).smoothLocus) := by
  intro x g
  obtain ⟨D, hD⟩ := exists_polynomialDerivation_lift_of_surjective ρ hρ d
  have hIdeal (j : J) : D (p j) ∈ Ideal.span (range p) := by
    rw [hp, hI]
    apply polynomialDerivation_preserves_comap ρ hD L hStable
    rw [← hI, ← hp]
    exact Ideal.subset_span (mem_range_self j)
  obtain ⟨A, hA, hEq⟩ := exists_continuousEquationOperators_of_polynomialIdeal p
    (fun j ↦ D (p j)) hIdeal
  have hv : ContDiffAt ℂ 1 (polynomialDerivationVectorField D) x :=
    (polynomialEquationValues_analyticAt _ x).contDiffAt
  refine ⟨D, hD, exists_analyticFlow_preserving_unionGraph_smoothLocus hn hm h c hc p hp e
    (U := univ) hv univ_mem hA.continuousOn (Eventually.of_forall fun z ↦ ?_)⟩
  exact (polynomialEquationValues_derivation_eq_jacobian p D z).symm.trans (hEq z)

end QtSelection.Geometry.HamiltonianFlow
