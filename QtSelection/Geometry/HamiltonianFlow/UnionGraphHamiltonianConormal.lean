import QtSelection.Geometry.HamiltonianFlow.TripleChartVerticalWeights
import QtSelection.Geometry.HamiltonianFlow.UnionGraphHamiltonianSeparation

/-!
# The homogeneous equation of a prescribed Hamiltonian direction

The signed trace form takes a vertically fixed orthogonal direction to a
weight-one conormal covector. Lifting this covector in the actual Ferrers
chart gives a graph equation whose Hamiltonian has the prescribed value.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.HamiltonianFlow

open Character MonomialChart.Atlas MonomialChart.Representable RowPolynomials TraceBridge

set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 4

variable {n m : ℕ}
variable (D : FerrersIndex.{0} n) (E : FerrersIndex.{0} m) (F : FerrersIndex.{0} (n + m))

local notation "𝒜" => TripleChartRing ℂ D E F
local notation "signs" => tripleWedgeSign (K := ℂ) D E F
local notation "formX" => tripleWedgeX (K := ℂ) D E F
local notation "formY" => tripleWedgeY (K := ℂ) D E F
local notation "scale" => tripleChartScale ℂ D E F 1
local notation "ω[" e "]" => pointedExactWedgeForm e signs formX formY

private theorem finiteDimensional_triplePointDerivation (e : 𝒜 →ₐ[ℂ] ℂ) :
    FiniteDimensional ℂ (PointDerivation e) := by
  let f := e.comp hilbertTripleChartLeft
  let g := e.comp hilbertTripleChartRight
  let k := e.comp hilbertTripleChartOutput
  let : FiniteDimensional ℂ (PointDerivation f) := finiteDimensional_chartDerivation f
  let : FiniteDimensional ℂ (PointDerivation g) := finiteDimensional_chartDerivation g
  let : FiniteDimensional ℂ (PointDerivation k) := finiteDimensional_chartDerivation k
  let : FiniteDimensional ℂ ((PointDerivation f × PointDerivation g) × PointDerivation k) :=
    Module.Finite.prod
  exact (tripleFerrersPointDerivationEquiv D E F e).symm.finiteDimensional

private theorem tripleWedgeForm_fixedPointAction (e : 𝒜 →ₐ[ℂ] ℂ) (s : ℂˣ)
    (he : e.comp (scale s).toAlgHom = e) (v w : PointDerivation e) :
    ω[e] (fixedPointDerivationAction e (scale s) he v)
      (fixedPointDerivationAction e (scale s) he w) = (s : ℂ) * ω[e] v w := by
  have h := tripleWedgeForm_scale D E F 1 s e v w
  simp only [Units.val_one, one_mul, pointedExactWedgeForm, restrictPointDerivation_apply,
    AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at h
  simp only [pointedExactWedgeForm, fixedPointDerivationAction_apply]
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  have hi : e (scale s (signs i)) = e (signs i) := AlgHom.congr_fun he (signs i)
  rw [hi]

/-- A vertically fixed Hamiltonian direction orthogonal to the graph
tangent is realized by an equation of vertical weight one. Every exact
regular Hamiltonian of that equation specializes to the given direction. -/
theorem exists_weightOne_equation_of_fixed_orthogonal
    (e : 𝒜 →ₐ[ℂ] ℂ) (he : ∀ s : ℂˣ, e.comp (scale s).toAlgHom = e)
    (I : Ideal 𝒜) (hStable : ∀ s : ℂˣ, Set.MapsTo (scale s) (I : Set 𝒜) I)
    (v : PointDerivation e)
    (hFixed : ∀ s : ℂˣ, fixedPointDerivationAction e (scale s) (he s) v = v)
    (hOrth : ∀ w : PointDerivation e, (∀ a ∈ I, w a = 0) → ω[e] v w = 0) :
    ∃ f ∈ I, HasVerticalWeight scale 1 f ∧
      ∀ V : Derivation ℂ 𝒜 𝒜,
        regularContraction (K := ℂ) signs formX formY V.liftKaehlerDifferential =
          KaehlerDifferential.D ℂ 𝒜 f → regularDerivationAt e V = v := by
  let : FiniteDimensional ℂ (PointDerivation e) := finiteDimensional_triplePointDerivation D E F e
  let ξ := pointedExactWedgeBilinForm e signs formX formY v
  have hWeight (s : ℂˣ) :
      (fixedPointDerivationAction e (scale s) (he s)).dualMap ξ = (s : ℂ) • ξ := by
    apply LinearMap.ext
    intro w
    change ω[e] v (fixedPointDerivationAction e (scale s) (he s) w) = (s : ℂ) * ω[e] v w
    simpa only [hFixed s] using tripleWedgeForm_fixedPointAction D E F e s (he s) v w
  obtain ⟨f, hf, hd, hw⟩ := exists_weightOne_equationDifferential_eq_of_conormal scale e he I
    hStable (tripleChart_verticalWeightSpan_eq_top D E F) ξ hOrth hWeight
  refine ⟨f, hf, hw, fun V hV ↦ ?_⟩
  let : Algebra 𝒜 ℂ := e.toAlgebra
  apply sub_eq_zero.mp
  apply tripleWedge_nondegenerate D E F e
  intro w
  have hEval : ω[e] (regularDerivationAt e V) w = ω[e] v w := by
    have h := pointedExactWedgeForm_regularDerivationAt_eq e signs formX formY V 1 f
      (by simpa only [one_smul] using hV) w
    rw [map_one, one_mul] at h
    exact h.trans (LinearMap.congr_fun hd w)
  have hSub : ω[e] (regularDerivationAt e V - v) w =
      ω[e] (regularDerivationAt e V) w - ω[e] v w := by
    simpa only [LinearMap.sub_apply, pointedExactWedgeBilinForm_apply] using
      LinearMap.congr_fun (map_sub (pointedExactWedgeBilinForm e signs formX formY)
        (regularDerivationAt e V) v) w
  rw [pointedExactWedgeForm_swap e signs formX formY (regularDerivationAt e V - v) w,
    hSub, hEval, sub_self, neg_zero]

variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "Y" => globalUnionGraphClosure ℂ hn hm h
local notation "base" => globalUnionGraphClosureToBase ℂ hn hm h
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap ℂ hn hm h)
local notation "ambient" => chartTripleInclusion ℂ D E F hn hm h
local notation "degrees" => tripleFerrersRowDegree D E F
local notation "coords" => tripleFerrersRowCoeffObservable D E F

/-- A vertically fixed direction orthogonal to the graph tangent and
transverse to common translation gives a separated point of the same
smoothness status. The homogeneous graph equation is obtained in the
original chart. -/
theorem exists_yFixedHamiltonian_separated_point_of_orthogonal
    (I : Ideal 𝒜) (b : Spec (CommRingCat.of (𝒜 ⧸ I)) ⟶ Y) [IsOpenImmersion b]
    (hb : b ≫ base = Spec.algebraMap ℂ (𝒜 ⧸ I))
    (hi : b ≫ j = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ ambient)
    (hStable : ∀ s : ℂˣ, Set.MapsTo (scale s) (I : Set 𝒜) I)
    (e : (𝒜 ⧸ I) →ₐ[ℂ] ℂ) (he : YFixedGraphPoint D E F e)
    (i : TripleFerrersRowIndex D E F) (hiDeg : 0 < degrees i) (z₀ : ℂ)
    (hInit : let ê := e.comp (Ideal.Quotient.mkₐ ℂ I)
      tripleCentres (fixedTripleRowsLeft D E F ê he) (fixedTripleRowsRight D E F ê he)
        (fixedTripleRowsOutput D E F ê he) ⊆ {z₀})
    (v : PointDerivation (e.comp (Ideal.Quotient.mkₐ ℂ I)))
    (hFixed : ∀ s a, v (scale s a) = v a)
    (hOrth : ∀ w : PointDerivation (e.comp (Ideal.Quotient.mkₐ ℂ I)),
      (∀ a ∈ I, w a = 0) → ω[e.comp (Ideal.Quotient.mkₐ ℂ I)] v w = 0)
    (hTrans : (fun k ↦ v (coords k)) ∉
      LinearMap.range (fderiv ℂ (translatedRowCoefficients degrees) z₀).toLinearMap) :
    ∃ (e' : (𝒜 ⧸ I) →ₐ[ℂ] ℂ) (he' : YFixedGraphPoint D E F e'),
      let ê := e'.comp (Ideal.Quotient.mkₐ ℂ I)
      let rowsL := fixedTripleRowsLeft D E F ê he'
      let rowsR := fixedTripleRowsRight D E F ê he'
      let rowsO := fixedTripleRowsOutput D E F ê he'
      (b (rationalPrime e') ∈ (base).smoothLocus ↔ b (rationalPrime e) ∈ (base).smoothLocus) ∧
        1 < (tripleCentres rowsL rowsR rowsO).card := by
  let ê := e.comp (Ideal.Quotient.mkₐ ℂ I)
  have hEval (s : ℂˣ) : ê.comp (scale s).toAlgHom = ê := AlgHom.ext (he s)
  have hV (s : ℂˣ) : fixedPointDerivationAction ê (scale s) (hEval s) v = v := by
    let : Algebra 𝒜 ℂ := ê.toAlgebra
    apply Derivation.ext
    exact hFixed s
  obtain ⟨f, hf, hw, hValue⟩ := exists_weightOne_equation_of_fixed_orthogonal D E F ê hEval I
    hStable v hV hOrth
  apply exists_yFixedHamiltonian_separated_point D E F hn hm h I b hb hi f hf
    (fun s ↦ by simpa only [zpow_one] using hw s) e he i hiDeg z₀ hInit
  intro V hV
  change (fun k ↦ regularDerivationAt ê V (coords k)) ∉
    LinearMap.range (fderiv ℂ (translatedRowCoefficients degrees) z₀).toLinearMap
  rw [hValue V hV]
  exact hTrans

end QtSelection.Geometry.HamiltonianFlow
