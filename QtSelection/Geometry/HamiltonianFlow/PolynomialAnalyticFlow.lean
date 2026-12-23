import QtSelection.Geometry.HamiltonianFlow.AnalyticFlow
import QtSelection.Geometry.HamiltonianFlow.DenseVanishing
import QtSelection.Geometry.HamiltonianFlow.PolynomialDerivationLift
import QtSelection.Geometry.HamiltonianFlow.PolynomialEquations
import QtSelection.Geometry.HamiltonianFlow.SmoothnessTransportPolynomial

/-!
# Polynomial derivations and analytic flows
-/

open Filter Metric MvPolynomial Set
open scoped Topology

namespace QtSelection.Geometry.HamiltonianFlow

variable {σ ι : Type*} [Fintype σ] [Fintype ι]

/-- A derivation of the polynomial ring gives a vector field by evaluating
its values on the coordinate functions. -/
noncomputable def polynomialDerivationVectorField
    (d : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ)) (x : σ → ℂ) : σ → ℂ :=
  polynomialEquationValues (fun i ↦ d (X i)) x

private theorem polynomialDerivation_eq_sum (d : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ)) :
    d = ∑ i, d (X i) • pderiv i := by
  classical
  apply MvPolynomial.derivation_ext
  intro j
  simp [pderiv_X, Pi.single_apply]

omit [Fintype ι] in
/-- Evaluating the algebraic derivative agrees with applying the analytic
Jacobian to the evaluated polynomial vector field. -/
theorem polynomialEquationValues_derivation_eq_jacobian
    (P : ι → MvPolynomial σ ℂ) (d : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (x : σ → ℂ) :
    polynomialEquationValues (fun i ↦ d (P i)) x =
      polynomialJacobianDerivative P x (polynomialDerivationVectorField d x) := by
  funext i
  rw [polynomialJacobianDerivative_apply]
  change eval x (d (P i)) = (∑ j, eval x ((P i).pderiv j) * eval x (d (X j)))
  have hExpansion : d (P i) = ∑ j, d (X j) * (P i).pderiv j := by
    conv_lhs => rw [polynomialDerivation_eq_sum d]
    simp
  rw [hExpansion, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, mul_comm]

end QtSelection.Geometry.HamiltonianFlow
