import QtSelection.Geometry.HamiltonianFlow.UnionGraphHamiltonianTorus
import QtSelection.Geometry.HamiltonianFlow.FixedUnionGraphFiniteTypeFlow
import QtSelection.Geometry.HamiltonianFlow.PolynomialFlowObservables

/-!
# The actual Hamiltonian trajectory on a vertically fixed union-graph chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter Set Metric MvPolynomial
open scoped Topology

namespace QtSelection.Geometry.HamiltonianFlow

open MonomialChart.Atlas Character

set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 2000000

variable {n m : ℕ}
variable (D : FerrersIndex n) (E : FerrersIndex m) (F : FerrersIndex (n + m))
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "𝒜" => TripleChartRing ℂ D E F
local notation "Y" => globalUnionGraphClosure ℂ hn hm h
local notation "base" => globalUnionGraphClosureToBase ℂ hn hm h
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap ℂ hn hm h)
local notation "ambient" => chartTripleInclusion ℂ D E F hn hm h
local notation "signs" => tripleWedgeSign (K := ℂ) D E F
local notation "formX" => tripleWedgeX (K := ℂ) D E F
local notation "formY" => tripleWedgeY (K := ℂ) D E F
local notation "scale" => tripleChartScale ℂ D E F 1

/-- The native graph points on the Hamiltonian trajectory stay vertically
fixed and retain their algebraic smoothness status. Every regular observable
has its initial derivative prescribed by the actual Hamiltonian derivation. -/
theorem exists_yFixedHamiltonian_trajectory
    (I : Ideal 𝒜) (b : Spec (CommRingCat.of (𝒜 ⧸ I)) ⟶ Y) [IsOpenImmersion b]
    (hb : b ≫ base = Spec.algebraMap ℂ (𝒜 ⧸ I))
    (hi : b ≫ j = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ ambient)
    (f : 𝒜) (hf : f ∈ I) (hWeight : ∀ s : ℂˣ, scale s f = (s : ℂ) • f)
    (e : (𝒜 ⧸ I) →ₐ[ℂ] ℂ)
    (hFixed : ∀ s a, e (Ideal.Quotient.mk I (scale s a)) = e (Ideal.Quotient.mk I a)) :
    ∃ (V : Derivation ℂ 𝒜 𝒜) (trajectory : ℝ → (𝒜 ⧸ I) →ₐ[ℂ] ℂ),
      regularContraction (K := ℂ) signs formX formY V.liftKaehlerDifferential =
        KaehlerDifferential.D ℂ 𝒜 f ∧
      trajectory 0 = e ∧
      (∀ a : 𝒜, HasDerivAt (fun t ↦ trajectory t (Ideal.Quotient.mk I a))
        (e (Ideal.Quotient.mk I (V a))) 0) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ),
        (b (rationalPrime (trajectory t)) ∈ (base).smoothLocus ↔ b (rationalPrime e) ∈ (base).smoothLocus) ∧
        (∀ s a, trajectory t (Ideal.Quotient.mk I (scale s a)) = trajectory t (Ideal.Quotient.mk I a))) := by
  classical
  let : Algebra.Smooth ℂ 𝒜 := tripleChart_algebraSmooth D E F hn hm h
  obtain ⟨V, hV, hStable, hComm⟩ := exists_regularHamiltonian_preserving_unionGraphChart_commute_yScale
    D E F hn hm h I b hb hi f hf hWeight
  obtain ⟨k, ρ, hρ, q, hq, l, p, hp, P, hLift, φ, r, hr, _, _, hFlow, hSmooth⟩ :=
    exists_analyticFlow_preserving_unionGraph_smoothLocus_and_fixed_of_finiteTypeChart hn hm h I V
      (fun ⦃a⦄ ha ↦ hStable a ha) b hb e scale
      (derivation_preserves_automorphismFamilyFixedIdeal scale V hComm) hFixed
  let x : Fin k → ℂ := fun i ↦ e (Ideal.Quotient.mk I (ρ (X i)))
  let γ (t : ℝ) := φ (x, t)
  let g := polynomialEquationValues p
  let trajectory (t : ℝ) : (𝒜 ⧸ I) →ₐ[ℂ] ℂ := if ht : g (γ t) = 0 then
    (polynomialRationalPointOfZero p hp (γ t) ht).comp q.symm.toAlgHom else e
  have h₀ : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hX : γ 0 = x := (hFlow x (mem_ball_self hr)).1
  have hTime : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-r) r := isOpen_Ioo.mem_nhds h₀
  have hZero : ∀ᶠ t in 𝓝 (0 : ℝ), g (γ t) = 0 := hTime.mono fun t ht ↦ (hSmooth t ht).choose
  have hInit : trajectory 0 = e := by
    apply AlgHom.ext
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, rfl⟩ := hρ a
    change (if ht : g (γ 0) = 0 then _ else e) (Ideal.Quotient.mk I (ρ a)) = _
    rw [dite_eq_left hZero.self_of_nhds, quotientGraphPoint_eval_eq_polynomialObservable ρ I q hq p hp]
    rw [hX]
    rw [← MvPolynomial.aeval_eq_eval]
    have hAEval : MvPolynomial.aeval x = (e.comp (Ideal.Quotient.mkₐ ℂ I)).comp ρ :=
      aeval_eq_composed_of_coordinates ρ (e.comp (Ideal.Quotient.mkₐ ℂ I)) (fun _ ↦ rfl)
    exact DFunLike.congr_fun hAEval a
  refine ⟨V, trajectory, hV, hInit, ?_, ?_⟩
  · intro a
    have hd := hasDerivAt_quotientGraphTrajectoryObservable ρ hρ I q hq p hp hLift (γ := γ)
      ((hFlow x (mem_ball_self hr)).2 0 h₀).1 hZero e (fun i ↦ congrFun hX.symm i) a
    apply hd.congr_of_eventuallyEq
    filter_upwards [hZero] with t hz
    have hz' : g (γ t) = 0 := hz
    have hz'' : polynomialEquationValues p (γ t) = 0 := hz
    simp only [trajectory, dite_eq_left hz', dite_eq_left hz'']
  · filter_upwards [hTime] with t ht
    obtain ⟨hz, hS, hF⟩ := hSmooth t ht
    have hz' : g (γ t) = 0 := hz
    simpa only [trajectory, dite_eq_left hz'] using And.intro hS hF

end QtSelection.Geometry.HamiltonianFlow
