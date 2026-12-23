import QtSelection.Geometry.CycleForm

/-!
# Matrix evaluation of characteristic forms

A ring homomorphism into matrices evaluates the coefficients of a
characteristic form entrywise. Its three formal variables are sent to
central scalar matrices, so the evaluation preserves multiplication.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.DeterminantLaw

variable {B R ρ : Type*} [CommRing B] [CommRing R] [Fintype ρ] [DecidableEq ρ]

private def pencilVariableMonoidHom :
    Multiplicative (Bool →₀ ℕ) →* Matrix ρ ρ (Polynomial (MvPolynomial Bool R)) :=
  ((Matrix.scalar ρ).comp Polynomial.C).toMonoidHom.comp (MvPolynomial.monomialOneHom R Bool)

private def evaluatePencilVariables (f : B →+* Matrix ρ ρ R) :
    MvPolynomial Bool B →+* Matrix ρ ρ (Polynomial (MvPolynomial Bool R)) :=
  AddMonoidAlgebra.liftNCRingHom ((Polynomial.C.comp MvPolynomial.C).mapMatrix.comp f)
    pencilVariableMonoidHom (fun b d ↦ by
      exact (Algebra.commutes (Polynomial.C (MvPolynomial.monomial d.toAdd (1 : R)))
        ((f b).map (Polynomial.C.comp MvPolynomial.C))).symm)

/-- Evaluate form coefficients by `f` and the three variables as central scalars. -/
def pencilEvaluation (f : B →+* Matrix ρ ρ R) :
    Polynomial (MvPolynomial Bool B) →+* Matrix ρ ρ (Polynomial (MvPolynomial Bool R)) :=
  Polynomial.eval₂RingHom' (evaluatePencilVariables f) (Matrix.scalar ρ Polynomial.X)
    (fun p ↦ (Algebra.commutes (Polynomial.X : Polynomial (MvPolynomial Bool R))
      (evaluatePencilVariables f p)).symm)

@[simp]
theorem pencilEvaluation_X (f : B →+* Matrix ρ ρ R) :
    pencilEvaluation f Polynomial.X = Matrix.scalar ρ Polynomial.X :=
  Polynomial.eval₂_X _ _

theorem pencilEvaluation_C_monomial (f : B →+* Matrix ρ ρ R) (d : Bool →₀ ℕ) (b : B) :
    pencilEvaluation f (Polynomial.C (MvPolynomial.monomial d b)) =
      (f b).map (Polynomial.C.comp MvPolynomial.C) *
        Matrix.scalar ρ (Polynomial.C (MvPolynomial.monomial d 1)) := by
  change Polynomial.eval₂ (evaluatePencilVariables f) (Matrix.scalar ρ Polynomial.X)
    (Polynomial.C (MvPolynomial.monomial d b)) = _
  rw [Polynomial.eval₂_C]
  exact AddMonoidAlgebra.liftNCRingHom_single _ _ _ d b

private theorem pencilEvaluation_C_mul_variable (f : B →+* Matrix ρ ρ R) (v : Bool) (b : B) :
    pencilEvaluation f (Polynomial.C (MvPolynomial.X v * MvPolynomial.C b)) =
      Polynomial.C (MvPolynomial.X v : MvPolynomial Bool R) •
        (f b).map (Polynomial.C.comp MvPolynomial.C) := by
  rw [mul_comm, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one,
    pencilEvaluation_C_monomial, Matrix.scalar_apply, ← Matrix.smul_eq_mul_diagonal]
  rfl

theorem pencilEvaluation_C_linearForm (f : B →+* Matrix ρ ρ R) (b c : B) :
    pencilEvaluation f (Polynomial.C (CycleForm.linearForm (b, c))) =
      Polynomial.C (MvPolynomial.X false : MvPolynomial Bool R) •
        (f b).map (Polynomial.C.comp MvPolynomial.C) +
      Polynomial.C (MvPolynomial.X true : MvPolynomial Bool R) •
        (f c).map (Polynomial.C.comp MvPolynomial.C) := by
  simp only [CycleForm.linearForm, map_add, pencilEvaluation_C_mul_variable]

/-- The evaluated monomial has coefficient `f b` at every matrix entry. -/
theorem pencilEvaluation_C_monomial_mul_X_pow_apply (f : B →+* Matrix ρ ρ R)
    (d : Bool →₀ ℕ) (b : B) (k : ℕ) (i j : ρ) :
    pencilEvaluation f (Polynomial.C (MvPolynomial.monomial d b) * Polynomial.X ^ k) i j =
      Polynomial.C (MvPolynomial.monomial d (f b i j)) * Polynomial.X ^ k := by
  let m : Polynomial (MvPolynomial Bool R) := Polynomial.C (MvPolynomial.monomial d 1)
  let z : Polynomial (MvPolynomial Bool R) := Polynomial.X
  have hPow : Matrix.scalar ρ z ^ k = Matrix.scalar ρ (z ^ k) := ((Matrix.scalar ρ).map_pow z k).symm
  have hMul : Matrix.scalar ρ m * Matrix.scalar ρ (z ^ k) = Matrix.scalar ρ (m * z ^ k) :=
    ((Matrix.scalar ρ).map_mul m (z ^ k)).symm
  rw [map_mul, map_pow, pencilEvaluation_C_monomial, pencilEvaluation_X]
  change ((f b).map (Polynomial.C.comp MvPolynomial.C) * Matrix.scalar ρ m * Matrix.scalar ρ z ^ k :
    Matrix ρ ρ (Polynomial (MvPolynomial Bool R))) i j = _
  rw [hPow, mul_assoc, hMul,
    Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.map_apply, ← mul_assoc, RingHom.comp_apply,
    ← Polynomial.C.map_mul, MvPolynomial.C_mul_monomial, mul_one]

private theorem mvPolynomial_coeff_add {T : Type*} [CommRing T]
    (p q : MvPolynomial Bool T) (d : Bool →₀ ℕ) : (p + q).coeff d = p.coeff d + q.coeff d :=
  (MvPolynomial.coeffAddMonoidHom d).map_add p q

/-- Reading each of the two layers of coefficients commutes with matrix evaluation. -/
theorem pencilEvaluation_apply_coeff_coeff (f : B →+* Matrix ρ ρ R)
    (p : Polynomial (MvPolynomial Bool B)) (i j : ρ) (k : ℕ) (d : Bool →₀ ℕ) :
    ((pencilEvaluation f p i j).coeff k).coeff d = f ((p.coeff k).coeff d) i j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, Matrix.add_apply, Polynomial.coeff_add, mvPolynomial_coeff_add, hp, hq]
  | monomial l q =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      induction q using MvPolynomial.induction_on' with
      | monomial e b =>
          rw [pencilEvaluation_C_monomial_mul_X_pow_apply]
          by_cases hkl : k = l <;> by_cases hde : e = d <;>
            simp [hkl, hde]
      | add q t hq ht =>
          simp only [map_add, add_mul, Matrix.add_apply, Polynomial.coeff_add,
            mvPolynomial_coeff_add, hq, ht]

/-- Coefficient extraction commutes with applying the evaluated matrix to a constant vector. -/
theorem pencilEvaluation_mulVec_coeff_coeff (f : B →+* Matrix ρ ρ R)
    (p : Polynomial (MvPolynomial Bool B)) (v : ρ → R) (i : ρ) (k : ℕ) (d : Bool →₀ ℕ) :
    ((((pencilEvaluation f p) *ᵥ (fun j ↦ Polynomial.C (MvPolynomial.C (v j)))) i).coeff k).coeff d =
      (f ((p.coeff k).coeff d) *ᵥ v) i := by
  simp only [Matrix.mulVec_apply_eq_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum,
    Polynomial.coeff_mul_C]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm _ (MvPolynomial.C (v j)), MvPolynomial.coeff_C_mul,
    pencilEvaluation_apply_coeff_coeff, mul_comm]

end QtSelection.Geometry.DeterminantLaw
