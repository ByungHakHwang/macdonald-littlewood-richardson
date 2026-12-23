import Mathlib.Algebra.MvPolynomial.PDeriv
import QtSelection.LR.Horn.Spectra.PolynomialMapGenericFibers

/-!
# Polynomial substitution and formal differentiation

The partial derivative of a substituted polynomial obeys the finite
chain rule. In a polynomial with one distinguished variable, partial
differentiation in that variable is ordinary polynomial differentiation.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {k σ τ : Type*} [CommRing k]

/-- The formal chain rule for substituting multivariable polynomials. -/
theorem pderiv_aeval_eq_sum [Fintype τ] (P : τ → MvPolynomial σ k) (j : σ)
    (g : MvPolynomial τ k) :
    MvPolynomial.pderiv j (MvPolynomial.aeval P g) =
      ∑ i, MvPolynomial.aeval P (MvPolynomial.pderiv i g) * MvPolynomial.pderiv j (P i) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.algebraMap_eq]
  | add u v hU hV =>
    simp only [map_add, hU, hV, add_mul, Finset.sum_add_distrib]
  | mul_X u a hU =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, hU, map_add,
      add_mul, Finset.sum_add_distrib]
    apply congrArg₂ (· + ·)
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    · rw [Fintype.sum_eq_single a (fun i hi ↦ ?_)]
      · simp only [MvPolynomial.pderiv_X_self, map_one, mul_one]
      · rw [MvPolynomial.pderiv_X_of_ne hi.symm, map_zero, mul_zero, zero_mul]

/-- The distinguished-variable partial derivative agrees with the
ordinary derivative in the polynomial presentation. -/
theorem optionEquivLeft_pderiv_none (g : MvPolynomial (Option τ) k) :
    MvPolynomial.optionEquivLeft k τ (MvPolynomial.pderiv none g) =
      (MvPolynomial.optionEquivLeft k τ g).derivative := by
  induction g using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.pderiv_C, map_zero, MvPolynomial.optionEquivLeft_C, Polynomial.derivative_C]
  | add u v hU hV => simp only [map_add, hU, hV]
  | mul_X u a hU =>
    cases a with
    | none => simp only [map_mul, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, hU,
        MvPolynomial.optionEquivLeft_X_none, Polynomial.derivative_mul, Polynomial.derivative_X, map_one]
    | some i => simp only [map_mul, map_add, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_of_ne (Option.some_ne_none i), hU, MvPolynomial.optionEquivLeft_X_some,
        Polynomial.derivative_mul, Polynomial.derivative_C, map_zero]

/-- Evaluation after isolating one variable is ordinary polynomial
evaluation with the other variables substituted into its coefficients. -/
theorem aeval_option_eq_aevalTower (P : τ → MvPolynomial σ k) (H : MvPolynomial σ k)
    (g : MvPolynomial (Option τ) k) :
    MvPolynomial.aeval (fun i ↦ Option.elim i H P) g =
      Polynomial.aevalTower (MvPolynomial.aeval P) H (MvPolynomial.optionEquivLeft k τ g) := by
  have he : MvPolynomial.aeval (fun i ↦ Option.elim i H P) =
      (Polynomial.aevalTower (MvPolynomial.aeval P) H).comp (MvPolynomial.optionEquivLeft k τ).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | none => simp only [MvPolynomial.aeval_X, Option.elim_none, AlgHom.comp_apply,
        AlgEquiv.coe_toAlgHom, MvPolynomial.optionEquivLeft_X_none, Polynomial.aevalTower_X]
    | some i => simp only [MvPolynomial.aeval_X, Option.elim_some, AlgHom.comp_apply,
        AlgEquiv.coe_toAlgHom, MvPolynomial.optionEquivLeft_X_some, Polynomial.aevalTower_C]
  exact congrArg (fun f : MvPolynomial (Option τ) k →ₐ[k] MvPolynomial σ k ↦ f g) he

end QtSelection.LR.Horn
