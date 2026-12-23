import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.MvPolynomial
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Right translation on homogeneous matrix polynomials

Right multiplication of the matrix variables gives a polynomial
representation at each degree. Its coefficient functions are compared
by evaluating on ordinary complex matrices.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {m : Type*}

/-- A polynomial function evaluated at a matrix. -/
abbrev matrixPolynomialEval (M : Matrix m m ℂ) (P : MvPolynomial (m × m) ℂ) : ℂ :=
  MvPolynomial.eval (fun z ↦ M z.1 z.2) P

/-- Polynomials agreeing at all matrices are equal. -/
theorem matrixPolynomial_ext {P Q : MvPolynomial (m × m) ℂ}
    (h : ∀ M : Matrix m m ℂ, matrixPolynomialEval M P = matrixPolynomialEval M Q) : P = Q := by
  apply MvPolynomial.funext
  intro v
  exact h (Matrix.of fun i j ↦ v (i,j))

variable [Fintype m]

private def rightMatrixEntry (G : Matrix m m ℂ) (z : m × m) : MvPolynomial (m × m) ℂ :=
  ∑ k : m, MvPolynomial.C (G k z.2) * MvPolynomial.X (z.1,k)

/-- Right translation of a polynomial in the entries of a matrix. -/
def rightMatrixPolynomial (G : Matrix m m ℂ) : MvPolynomial (m × m) ℂ →ₐ[ℂ] MvPolynomial (m × m) ℂ :=
  MvPolynomial.aeval (rightMatrixEntry G)

theorem matrixPolynomialEval_rightMatrixPolynomial (G M : Matrix m m ℂ) (P : MvPolynomial (m × m) ℂ) :
    matrixPolynomialEval M (rightMatrixPolynomial G P) = matrixPolynomialEval (M*G) P := by
  change MvPolynomial.aeval _ (MvPolynomial.aeval _ P) = MvPolynomial.aeval _ P
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun y ↦ MvPolynomial.aeval y P)
  funext z
  change MvPolynomial.eval (fun z ↦ M z.1 z.2) (rightMatrixEntry G z) = (M*G) z.1 z.2
  simp only [rightMatrixEntry, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem rightMatrixPolynomial_mul (G H : Matrix m m ℂ) (P : MvPolynomial (m × m) ℂ) :
    rightMatrixPolynomial (G*H) P = rightMatrixPolynomial G (rightMatrixPolynomial H P) := by
  apply matrixPolynomial_ext
  intro M
  simp only [matrixPolynomialEval_rightMatrixPolynomial, Matrix.mul_assoc]

theorem rightMatrixPolynomial_one [DecidableEq m] (P : MvPolynomial (m × m) ℂ) : rightMatrixPolynomial 1 P = P := by
  apply matrixPolynomial_ext
  intro M
  simp only [matrixPolynomialEval_rightMatrixPolynomial, Matrix.mul_one]

theorem isHomogeneous_rightMatrixPolynomial (G : Matrix m m ℂ) {d : ℕ} {P : MvPolynomial (m × m) ℂ}
    (hP : P.IsHomogeneous d) : (rightMatrixPolynomial G P).IsHomogeneous d := by
  have hEntry (z : m × m) : (rightMatrixEntry G z).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦ (MvPolynomial.isHomogeneous_X ℂ _).C_mul (G k z.2)
  simpa only [rightMatrixPolynomial, MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq, one_mul] using
    hP.eval₂ MvPolynomial.C (rightMatrixEntry G) (fun c ↦ MvPolynomial.isHomogeneous_C _ c) hEntry

/-- The finite-degree right translation representation on matrix
polynomials. -/
def rightHomogeneousMatrixPolynomialRepresentation [DecidableEq m] (d : ℕ) : Representation ℂ (Matrix m m ℂ)
    (MvPolynomial.homogeneousSubmodule (m × m) ℂ d) where
  toFun G := ((rightMatrixPolynomial G).toLinearMap.restrict
    (fun _ hP ↦ isHomogeneous_rightMatrixPolynomial G hP))
  map_one' := LinearMap.ext fun P ↦ Subtype.ext (rightMatrixPolynomial_one P.val)
  map_mul' G H := LinearMap.ext fun P ↦ Subtype.ext (rightMatrixPolynomial_mul G H P.val)

end QtSelection.LR.Horn
