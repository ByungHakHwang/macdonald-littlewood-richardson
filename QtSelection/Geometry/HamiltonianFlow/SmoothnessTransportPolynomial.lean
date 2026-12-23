import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Analytic derivatives of finite polynomial equation lists

The Fréchet derivative has the same entries as the formal polynomial
Jacobian. This identifies the derivative kernel used by the flow with
the linearized algebraic equations.
-/

noncomputable section

namespace QtSelection.Geometry.HamiltonianFlow

open MvPolynomial

/-- Vanishing on the listed polynomials is equivalent to vanishing on their ideal. -/
theorem span_range_le_eval_ker_iff {R σ J : Type*} [CommSemiring R]
    (p : J → MvPolynomial σ R) (x : σ → R) :
    Ideal.span (Set.range p) ≤ RingHom.ker (eval x) ↔ (fun j ↦ eval x (p j)) = 0 := by
  rw [Ideal.span_le, Set.range_subset_iff, funext_iff]
  rfl

variable {K σ J : Type*} [NontriviallyNormedField K] [Fintype σ]

/-- The continuous linear derivative of polynomial evaluation, expressed
in terms of formal partial derivatives. -/
def polynomialDerivative (p : MvPolynomial σ K) (x : σ → K) : (σ → K) →L[K] K :=
  ∑ i, eval x (p.pderiv i) • ContinuousLinearMap.proj i

@[simp] theorem polynomialDerivative_apply (p : MvPolynomial σ K) (x v : σ → K) :
    polynomialDerivative p x v = ∑ i, eval x (p.pderiv i) * v i := by
  simp [polynomialDerivative]

/-- A polynomial function is differentiable with the formal polynomial
partials forming its derivative. -/
theorem hasFDerivAt_polynomialEval (p : MvPolynomial σ K) (x : σ → K) :
    HasFDerivAt (fun z ↦ eval z p) (polynomialDerivative p x) x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h : polynomialDerivative (C c) x = 0 := by
      ext v
      simp
    simpa only [eval_C, h] using (hasFDerivAt_const (𝕜 := K) c x)
  | add p q hp hq =>
    have h : polynomialDerivative (p + q) x =
        polynomialDerivative p x + polynomialDerivative q x := by
      ext v
      simp [add_mul, Finset.sum_add_distrib]
    simpa only [map_add, h] using hp.fun_add hq
  | mul_X p j hp =>
    have h : polynomialDerivative (p * X j) x =
        eval x p • ContinuousLinearMap.proj j + x j • polynomialDerivative p x := by
      ext v
      simp only [polynomialDerivative_apply, pderiv_mul, pderiv_X, map_add, map_mul,
        eval_X, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      rw [add_comm (∑ i, eval x (p.pderiv i) * x j * v i)]
      apply congrArg₂ (· + ·)
      · have hSingle (i : σ) :
            eval x p * eval x (Pi.single (M := fun _ ↦ MvPolynomial σ K) i 1 j) * v i =
              if j = i then eval x p * v i else 0 := by
          by_cases hij : j = i <;> simp [hij]
        simp_rw [hSingle]
        simp
      · exact Finset.sum_congr rfl fun i _ ↦ by ac_rfl
    simpa only [map_mul, eval_X, h] using hp.fun_mul (hasFDerivAt_apply j x)


/-- The derivative of a list of equations is the list of their linearized
equations. -/
def polynomialJacobianDerivative (p : J → MvPolynomial σ K) (x : σ → K) :
    (σ → K) →L[K] (J → K) :=
  ContinuousLinearMap.pi (fun j ↦ polynomialDerivative (p j) x)

@[simp] theorem polynomialJacobianDerivative_apply (p : J → MvPolynomial σ K) (x v : σ → K)
    (j : J) :
    polynomialJacobianDerivative p x v j = ∑ i, eval x ((p j).pderiv i) * v i := by
  simp [polynomialJacobianDerivative]

theorem hasFDerivAt_polynomialEquationList (p : J → MvPolynomial σ K) (x : σ → K) :
    HasFDerivAt (fun z j ↦ eval z (p j)) (polynomialJacobianDerivative p x) x :=
  hasFDerivAt_pi.mpr (fun j ↦ hasFDerivAt_polynomialEval (p j) x)

end QtSelection.Geometry.HamiltonianFlow
