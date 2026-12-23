import QtSelection.Geometry.HamiltonianFlow.UnionGraphFiniteTypeFlow
import QtSelection.Geometry.HamiltonianFlow.UnionGraphFixedFlow

/-!
# One analytic flow preserving fixedness and the union-graph smooth locus
-/

open AlgebraicGeometry CategoryTheory Filter Metric MvPolynomial Set
open scoped Topology

namespace QtSelection.Geometry.HamiltonianFlow

open MonomialChart.Atlas

/-- A single analytic flow of a finite-type chart derivation preserves the
union graph smooth locus and simultaneous fixedness of its original quotient
points, wherever the derivation preserves both defining ideals. -/
theorem exists_analyticFlow_preserving_unionGraph_smoothLocus_and_fixed_of_finiteTypeChart
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
    {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (L : Ideal R) (d : Derivation ℂ R R) (hStable : ∀ ⦃a⦄, a ∈ L → d a ∈ L)
    (c : Spec (CommRingCat.of (R ⧸ L)) ⟶ globalUnionGraphClosure ℂ hn hm h)
    [IsOpenImmersion c]
    (hc : c ≫ globalUnionGraphClosureToBase ℂ hn hm h = Spec.algebraMap ℂ (R ⧸ L))
    (e : (R ⧸ L) →ₐ[ℂ] ℂ) {ι : Type*} (τ : ι → R ≃ₐ[ℂ] R)
    (hFixedIdeal : ∀ ⦃a⦄, a ∈ automorphismFamilyFixedIdeal τ → d a ∈ automorphismFamilyFixedIdeal τ)
    (hFixed₀ : ∀ i a, e (Ideal.Quotient.mk L (τ i a)) = e (Ideal.Quotient.mk L a)) :
    ∃ (k : ℕ) (ρ : MvPolynomial (Fin k) ℂ →ₐ[ℂ] R), Function.Surjective ρ ∧
      ∃ (q : (MvPolynomial (Fin k) ℂ ⧸ L.comap ρ.toRingHom) ≃ₐ[ℂ] (R ⧸ L)),
        (∀ p, q (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk L (ρ p)) ∧
        ∃ (l : ℕ) (p : Fin l → MvPolynomial (Fin k) ℂ)
          (hp : Ideal.span (range p) = L.comap ρ.toRingHom),
        ∃ D : Derivation ℂ (MvPolynomial (Fin k) ℂ) (MvPolynomial (Fin k) ℂ),
          (∀ f, ρ (D f) = d (ρ f)) ∧
          let x : Fin k → ℂ := fun i ↦ e (Ideal.Quotient.mk L (ρ (X i)))
          let g : (Fin k → ℂ) → Fin l → ℂ := polynomialEquationValues p
          let base := globalUnionGraphClosureToBase ℂ hn hm h
          ∃ (φ : (Fin k → ℂ) × ℝ → (Fin k → ℂ)) (r : ℝ), 0 < r ∧
            ContinuousOn φ (ball x r ×ˢ Ioo (-r) r) ∧
            (∀ t ∈ Ioo (-r) r, AnalyticOnNhd ℂ (fun z ↦ φ (z, t)) (ball x r)) ∧
            (∀ z ∈ ball x r, φ (z, 0) = z ∧ ∀ t ∈ Ioo (-r) r,
              HasDerivAt (fun s ↦ φ (z, s)) (polynomialDerivationVectorField D (φ (z, t))) t ∧
              (g (φ (z, t)) = 0 ↔ g z = 0) ∧ φ (φ (z, t), -t) = z) ∧
            (∀ t ∈ Ioo (-r) r, ∃ hy : g (φ (x, t)) = 0,
              let e' := (polynomialRationalPointOfZero p hp (φ (x, t)) hy).comp q.symm.toAlgHom
              (c (rationalPrime e') ∈ base.smoothLocus ↔ c (rationalPrime e) ∈ base.smoothLocus) ∧
              (∀ i a, e' (Ideal.Quotient.mk L (τ i a)) = e' (Ideal.Quotient.mk L a))) := by
  obtain ⟨k, ρ, hρ, q, hq, l, p, hp, D, hLift, φ, r, hr, hCont, hReg, hFlow, hSmooth⟩ :=
    exists_analyticFlow_preserving_unionGraph_smoothLocus_of_finiteTypeChart hn hm h L d hStable c hc e
  let x (i : Fin k) := e (Ideal.Quotient.mk L (ρ (X i)))
  let γ (t : ℝ) := φ (x, t)
  have h₀ : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hγ : IsIntegralCurveAt γ (fun _ ↦ polynomialDerivationVectorField D) 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds h₀] with t ht
    exact ((hFlow x (mem_ball_self hr)).2 t ht).1
  have hEvent := eventually_fixed_of_quotientGraphCurve ρ hρ L q hq p hp τ hFixedIdeal
    hLift hγ e ((hFlow x (mem_ball_self hr)).1) hFixed₀
  obtain ⟨s, hs, hSmall⟩ := Metric.eventually_nhds_iff_ball.mp hEvent
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hSmall
  let r' := min r s
  have hr' : 0 < r' := lt_min hr hs
  have hB : ball x r' ⊆ ball x r := ball_subset_ball (min_le_left _ _)
  have hT : Ioo (-r') r' ⊆ Ioo (-r) r := Ioo_subset_Ioo
    (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hT' : Ioo (-r') r' ⊆ Ioo (-s) s := Ioo_subset_Ioo
    (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  refine ⟨k, ρ, hρ, q, hq, l, p, hp, D, hLift, φ, r', hr', hCont.mono (Set.prod_mono hB hT),
    fun t ht ↦ (hReg t (hT ht)).mono hB,
    fun z hz ↦ ⟨(hFlow z (hB hz)).1, fun t ht ↦ (hFlow z (hB hz)).2 t (hT ht)⟩, ?_⟩
  intro t ht
  obtain ⟨hy, hSM⟩ := hSmooth t (hT ht)
  exact ⟨hy, hSM, hSmall t (hT' ht) hy⟩

end QtSelection.Geometry.HamiltonianFlow
