import QtSelection.Geometry.HamiltonianFlow.YFixedGraphRowObservables
import QtSelection.Geometry.HamiltonianFlow.YFixedUnionGraphTrajectory

/-!
# Support separation by the actual Hamiltonian flow of a graph equation
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter Set
open scoped Topology

namespace QtSelection.Geometry.HamiltonianFlow

open MonomialChart.Atlas Character RowPolynomials

set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 4

variable {n m : ℕ}
variable (D : FerrersIndex.{0} n) (E : FerrersIndex.{0} m) (F : FerrersIndex.{0} (n + m))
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
local notation "degrees" => tripleFerrersRowDegree D E F
local notation "coords" => tripleFerrersRowCoeffObservable D E F

/-- A vertically fixed point of the original affine graph quotient. -/
def YFixedGraphPoint {I : Ideal 𝒜} (e : (𝒜 ⧸ I) →ₐ[ℂ] ℂ) : Prop :=
  ∀ s a, e (Ideal.Quotient.mk I (scale s a)) = e (Ideal.Quotient.mk I a)

/-- A transverse same-weight graph equation moves a one-centre point to an
actual graph point with several centres and the same smoothness status.
The transverse direction is measured in the original row coefficients. -/
theorem exists_yFixedHamiltonian_separated_point
    (I : Ideal 𝒜) (b : Spec (CommRingCat.of (𝒜 ⧸ I)) ⟶ Y) [IsOpenImmersion b]
    (hb : b ≫ base = Spec.algebraMap ℂ (𝒜 ⧸ I))
    (hi : b ≫ j = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ ambient)
    (f : 𝒜) (hf : f ∈ I) (hWeight : ∀ s : ℂˣ, scale s f = (s : ℂ) • f)
    (e : (𝒜 ⧸ I) →ₐ[ℂ] ℂ) (he : YFixedGraphPoint D E F e)
    (i : TripleFerrersRowIndex D E F) (hiDeg : 0 < degrees i) (z₀ : ℂ)
    (hInit : let ê := e.comp (Ideal.Quotient.mkₐ ℂ I)
      tripleCentres (fixedTripleRowsLeft D E F ê he) (fixedTripleRowsRight D E F ê he)
        (fixedTripleRowsOutput D E F ê he) ⊆ {z₀})
    (hTrans : ∀ V : Derivation ℂ 𝒜 𝒜,
      regularContraction (K := ℂ) signs formX formY V.liftKaehlerDifferential =
        KaehlerDifferential.D ℂ 𝒜 f →
      (fun k ↦ e (Ideal.Quotient.mk I (V (coords k)))) ∉
        LinearMap.range (fderiv ℂ (translatedRowCoefficients degrees) z₀).toLinearMap) :
    ∃ (e' : (𝒜 ⧸ I) →ₐ[ℂ] ℂ) (he' : YFixedGraphPoint D E F e'),
      let ê := e'.comp (Ideal.Quotient.mkₐ ℂ I)
      let rowsL := fixedTripleRowsLeft D E F ê he'
      let rowsR := fixedTripleRowsRight D E F ê he'
      let rowsO := fixedTripleRowsOutput D E F ê he'
      (b (rationalPrime e') ∈ (base).smoothLocus ↔ b (rationalPrime e) ∈ (base).smoothLocus) ∧
        1 < (tripleCentres rowsL rowsR rowsO).card := by
  classical
  obtain ⟨V, traj, hV, hZero, hDeriv, hFlow⟩ := exists_yFixedHamiltonian_trajectory
    D E F hn hm h I b hb hi f hf hWeight e he
  let e' (t : ℝ) : (𝒜 ⧸ I) →ₐ[ℂ] ℂ := if YFixedGraphPoint D E F (traj t) then traj t else e
  have he' (t : ℝ) : YFixedGraphPoint D E F (e' t) := by
    by_cases ht : YFixedGraphPoint D E F (traj t)
    · simpa only [e', ite_eq_left ht] using ht
    · simpa only [e', ite_eq_right ht] using he
  have hEq : ∀ᶠ t in 𝓝 (0 : ℝ), e' t = traj t := hFlow.mono fun t ht ↦ by
    have ht' : YFixedGraphPoint D E F (traj t) := ht.2
    exact ite_eq_left ht'
  have hInitial : e' 0 = e := hEq.self_of_nhds.trans hZero
  let ê (t : ℝ) := (e' t).comp (Ideal.Quotient.mkₐ ℂ I)
  let rowsL (t : ℝ) := fixedTripleRowsLeft D E F (ê t) (he' t)
  let rowsR (t : ℝ) := fixedTripleRowsRight D E F (ê t) (he' t)
  let rowsO (t : ℝ) := fixedTripleRowsOutput D E F (ê t) (he' t)
  have hD : HasDerivAt (fun t ↦ RowTriple.coefficientPoint (rowsL t) (rowsR t) (rowsO t) degrees)
      (fun k ↦ e (Ideal.Quotient.mk I (V (coords k)))) 0 := by
    have hd := hasDerivAt_pi.mpr (fun k ↦ hDeriv (coords k))
    apply hd.congr_of_eventuallyEq
    filter_upwards [hEq] with t ht
    change RowTriple.coefficientPoint (rowsL t) (rowsR t) (rowsO t) degrees = _
    rw [← fixedTripleRows_evalRowObservable D E F (ê t) (he' t)]
    funext k
    change e' t (Ideal.Quotient.mk I (coords k)) = _
    rw [ht]
  have hDegree : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a,
      (RowTriple.polynomial (rowsL t) (rowsR t) (rowsO t) a).natDegree = degrees a :=
    Eventually.of_forall fun t ↦ fixedTripleRows_degree D E F (ê t) (he' t)
  have hInitialRows (a : (𝒜 ⧸ I) →ₐ[ℂ] ℂ) (ha : YFixedGraphPoint D E F a) (h : a = e) :
      let a' := a.comp (Ideal.Quotient.mkₐ ℂ I)
      tripleCentres (fixedTripleRowsLeft D E F a' ha) (fixedTripleRowsRight D E F a' ha)
        (fixedTripleRowsOutput D E F a' ha) ⊆ {z₀} := by
    subst a
    exact hInit
  have hInit' : tripleCentres (rowsL 0) (rowsR 0) (rowsO 0) ⊆ {z₀} :=
    hInitialRows (e' 0) (he' 0) hInitial
  have hSeparated := RowTriple.eventually_one_lt_card_tripleCentres_of_transverse degrees i hiDeg
    hDegree hInit' hD (hTrans V hV)
  have hOther := (hFlow.and hEq).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  obtain ⟨t, ht, hS, hEqT⟩ := (hSeparated.and hOther).exists
  refine ⟨e' t, he' t, ?_, ht⟩
  rw [hEqT]
  exact hS.1

end QtSelection.Geometry.HamiltonianFlow
