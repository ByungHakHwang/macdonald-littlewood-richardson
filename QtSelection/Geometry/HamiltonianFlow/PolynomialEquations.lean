import QtSelection.Geometry.HamiltonianFlow.ComplexFlow
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Local flow from polynomial ideal preservation
-/

open Filter Matrix Metric Set
open scoped Topology

namespace QtSelection.Geometry.HamiltonianFlow

variable {σ ι : Type*} [Fintype σ] [Fintype ι]

/-- Evaluate a finite list of multivariate polynomial equations on the
complex coordinate space. -/
noncomputable def polynomialEquationValues (P : ι → MvPolynomial σ ℂ) (x : σ → ℂ) : ι → ℂ :=
  fun i ↦ MvPolynomial.eval x (P i)

theorem polynomialEquationValues_analyticAt (P : ι → MvPolynomial σ ℂ) (x : σ → ℂ) :
    AnalyticAt ℂ (polynomialEquationValues P) x := by
  apply AnalyticAt.pi
  exact fun i ↦ (AnalyticOnNhd.eval_mvPolynomial (P i)) x (mem_univ _)

/-- Matrix-vector multiplication as a continuous linear map of matrices
into continuous linear operators on the finite equation space. -/
private noncomputable def continuousMulVec :
    Matrix ι ι ℂ →L[ℂ] (ι → ℂ) →L[ℂ] ι → ℂ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℂ ℂ)).toContinuousLinearMap

omit [Fintype σ] in
/-- A list of polynomial derivatives in the defining ideal admits a
continuous matrix of coefficients after evaluation on the complex chart. -/
theorem exists_continuousEquationOperators_of_polynomialIdeal
    (P Q : ι → MvPolynomial σ ℂ) (h : ∀ i, Q i ∈ Ideal.span (range P)) :
    ∃ A : (σ → ℂ) → (ι → ℂ) →L[ℂ] (ι → ℂ), Continuous A ∧
      ∀ x, polynomialEquationValues Q x = A x (polynomialEquationValues P x) := by
  choose a ha using fun i ↦ Ideal.mem_span_range_iff_exists_fun.mp (h i)
  let matrix (x : σ → ℂ) : Matrix ι ι ℂ := fun i j ↦ MvPolynomial.eval x (a i j)
  have hMatrix : Continuous matrix :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (a i j).continuous_eval
  refine ⟨continuousMulVec ∘ matrix, continuousMulVec.continuous.comp hMatrix, fun x ↦ ?_⟩
  funext i
  change MvPolynomial.eval x (Q i) =
    ∑ j, MvPolynomial.eval x (a i j) * MvPolynomial.eval x (P j)
  rw [← ha i, map_sum]
  simp only [map_mul]

end QtSelection.Geometry.HamiltonianFlow
