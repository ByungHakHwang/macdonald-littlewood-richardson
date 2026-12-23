import Mathlib.Analysis.Complex.Polynomial.Basic
import QtSelection.Geometry.HamiltonianFlow.AffineSmoothnessBridge
import QtSelection.Geometry.HamiltonianFlow.AnalyticFlow
import QtSelection.Geometry.HamiltonianFlow.SmoothnessTransportQuotientTangent
import QtSelection.Geometry.HamiltonianFlow.UnionGraphLocalDimension

/-!
# Algebraic smoothness along an analytic flow on the union graph
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter Metric Set
open scoped Topology

namespace QtSelection.Geometry.HamiltonianFlow

variable {σ J : Type} [Fintype σ] [Fintype J]

/-- A complex common zero of generators defines a complex point of their affine closed scheme. -/
def polynomialRationalPointOfZero {I : Ideal (MvPolynomial σ ℂ)} (p : J → MvPolynomial σ ℂ)
    (hp : Ideal.span (range p) = I) (y : σ → ℂ)
    (hy : (fun j ↦ MvPolynomial.eval y (p j)) = 0) : (MvPolynomial σ ℂ ⧸ I) →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ I (MvPolynomial.aeval y) fun a ha ↦ by
    have hI : I ≤ RingHom.ker (MvPolynomial.eval y) :=
      hp ▸ (span_range_le_eval_ker_iff p y).mpr hy
    exact hI ha

omit [Fintype σ] [Fintype J] in
@[simp]
theorem polynomialRationalPointOfZero_X {I : Ideal (MvPolynomial σ ℂ)}
    (p : J → MvPolynomial σ ℂ) (hp : Ideal.span (range p) = I) (y : σ → ℂ)
    (hy : (fun j ↦ MvPolynomial.eval y (p j)) = 0) (i : σ) :
    polynomialRationalPointOfZero p hp y hy (Ideal.Quotient.mk I (MvPolynomial.X i)) = y i := by
  change MvPolynomial.aeval y (MvPolynomial.X i) = y i
  exact MvPolynomial.aeval_X y i

/-- The prime of an affine complex scheme defined by a complex point. -/
def rationalPrime {R : Type} [CommRing R] [Algebra ℂ R] (e : R →ₐ[ℂ] ℂ) : PrimeSpectrum R :=
  ⟨RingHom.ker e.toRingHom, RingHom.ker_isPrime e.toRingHom⟩

instance {R : Type} [CommRing R] [Algebra ℂ R] (e : R →ₐ[ℂ] ℂ) :
    (rationalPrime e).asIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective e.toRingHom fun z ↦ ⟨algebraMap ℂ R z, e.commutes z⟩

open MonomialChart.Atlas

variable {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "Y" => globalUnionGraphClosure ℂ hn hm h
local notation "base" => globalUnionGraphClosureToBase ℂ hn hm h
local notation "coords(" e "," I ")" => fun i ↦ e (Ideal.Quotient.mk I (MvPolynomial.X i))

/-- On the actual graph, equality of the dimensions of equation tangent
kernels at two complex points transfers algebraic smoothness. -/
theorem unionGraph_smooth_of_tangentFinrank_eq {I : Ideal (MvPolynomial σ ℂ)}
    (c : Spec (CommRingCat.of (MvPolynomial σ ℂ ⧸ I)) ⟶ Y) [IsOpenImmersion c]
    (hc : c ≫ base = Spec.algebraMap ℂ (MvPolynomial σ ℂ ⧸ I))
    (p : J → MvPolynomial σ ℂ) (hp : Ideal.span (range p) = I)
    (e₀ e₁ : (MvPolynomial σ ℂ ⧸ I) →ₐ[ℂ] ℂ)
    (hTan : Module.finrank ℂ (polynomialJacobianDerivative p (coords(e₀, I))).toLinearMap.ker =
      Module.finrank ℂ (polynomialJacobianDerivative p (coords(e₁, I))).toLinearMap.ker)
    (hs : c (rationalPrime e₁) ∈ (base).smoothLocus) :
    c (rationalPrime e₀) ∈ (base).smoothLocus := by
  let : Algebra.FinitePresentation ℂ (MvPolynomial σ ℂ ⧸ I) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  rw [mem_smoothLocus_openAffine_iff base c hc] at hs ⊢
  have hI : ∀ j, p j ∈ I := fun j ↦ hp ▸ Ideal.subset_span (mem_range_self j)
  apply isSmoothAt_of_polynomialTangentFinrank_le_localDimension I e₀ p hI
  have hDim₀ := globalUnionGraphClosure_chart_ringKrullDim_atMaximal_eq ℂ hn hm h c
    (rationalPrime e₀).asIdeal
  have hDim₁ := globalUnionGraphClosure_chart_ringKrullDim_atMaximal_eq ℂ hn hm h c
    (rationalPrime e₁).asIdeal
  change _ ≤ ringKrullDim (Localization.AtPrime (rationalPrime e₀).asIdeal)
  rw [hTan, hDim₀, ← hDim₁]
  exact polynomialTangentFinrank_le_localDimension_of_isSmoothAt I e₁ p hp hs

/-- In a polynomial presentation of an affine graph chart, an equation-preserving
field has actual analytic local time maps. Each small time preserves membership
in the native scheme smooth locus for the trajectory through the given point. -/
theorem exists_analyticFlow_preserving_unionGraph_smoothLocus
    {I : Ideal (MvPolynomial σ ℂ)}
    (c : Spec (CommRingCat.of (MvPolynomial σ ℂ ⧸ I)) ⟶ Y) [IsOpenImmersion c]
    (hc : c ≫ base = Spec.algebraMap ℂ (MvPolynomial σ ℂ ⧸ I))
    (p : J → MvPolynomial σ ℂ) (hp : Ideal.span (range p) = I)
    (e : (MvPolynomial σ ℂ ⧸ I) →ₐ[ℂ] ℂ)
    {v : (σ → ℂ) → (σ → ℂ)} {A : (σ → ℂ) → ((J → ℂ) →L[ℂ] (J → ℂ))}
    {U : Set (σ → ℂ)} :
    let x : σ → ℂ := coords(e, I)
    let g : (σ → ℂ) → J → ℂ := fun z j ↦ MvPolynomial.eval z (p j)
    ContDiffAt ℂ 1 v x → U ∈ 𝓝 x → ContinuousOn A U →
    (∀ᶠ z in 𝓝 x, polynomialJacobianDerivative p z (v z) = A z (g z)) →
    ∃ (φ : (σ → ℂ) × ℝ → (σ → ℂ)) (r : ℝ), 0 < r ∧
      ContinuousOn φ (ball x r ×ˢ Ioo (-r) r) ∧
      (∀ t ∈ Ioo (-r) r, AnalyticOnNhd ℂ (fun z ↦ φ (z, t)) (ball x r)) ∧
      (∀ z ∈ ball x r, φ (z, 0) = z ∧ ∀ t ∈ Ioo (-r) r,
        HasDerivAt (fun s ↦ φ (z, s)) (v (φ (z, t))) t ∧
        (g (φ (z, t)) = 0 ↔ g z = 0) ∧ φ (φ (z, t), -t) = z) ∧
      (∀ t ∈ Ioo (-r) r, ∃ hy : g (φ (x, t)) = 0,
        c (rationalPrime (polynomialRationalPointOfZero p hp (φ (x, t)) hy)) ∈ (base).smoothLocus ↔
          c (rationalPrime e) ∈ (base).smoothLocus) := by
  intro x g hv hU hA hD
  have hZero : g x = 0 := by
    funext j
    change MvPolynomial.eval x (p j) = 0
    rw [eval_rationalPoint_eq I e,
      Ideal.Quotient.eq_zero_iff_mem.mpr (hp ▸ Ideal.subset_span (mem_range_self j)), map_zero]
  obtain ⟨φ, r, hr, hCont, hReg, hFlow, hKernel⟩ :=
    exists_analyticComplexFlow_with_tangentKernelEquiv hv hU hA
      (hD.mono fun z hz ↦ ⟨hasFDerivAt_polynomialEquationList p z, hz⟩) hZero
  refine ⟨φ, r, hr, hCont, hReg, hFlow, fun t ht ↦ ?_⟩
  have hy : g (φ (x, t)) = 0 := (((hFlow x (mem_ball_self hr)).2 t ht).2.1).mpr hZero
  let e' := polynomialRationalPointOfZero p hp (φ (x, t)) hy
  have hCoords : (coords(e', I)) = φ (x, t) := funext (polynomialRationalPointOfZero_X p hp _ hy)
  obtain ⟨k⟩ := hKernel t ht
  have hTan : Module.finrank ℂ (polynomialJacobianDerivative p (coords(e, I))).toLinearMap.ker =
      Module.finrank ℂ (polynomialJacobianDerivative p (coords(e', I))).toLinearMap.ker := by
    rw [hCoords]
    exact k.finrank_eq
  exact ⟨hy, unionGraph_smooth_of_tangentFinrank_eq hn hm h c hc p hp e e' hTan,
    unionGraph_smooth_of_tangentFinrank_eq hn hm h c hc p hp e' e hTan.symm⟩

end QtSelection.Geometry.HamiltonianFlow
