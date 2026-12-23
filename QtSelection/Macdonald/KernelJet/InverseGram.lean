module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Data.Matrix.Mul

/-!
# Jets of inverse Gram matrices

If a coefficient kernel specializes to the identity and is inverse to the
Gram matrix, then their first-order parts are negatives of one another.
-/

@[expose] public section

namespace QtSelection.Macdonald.KernelJet

variable {K ι : Type*} [CommRing K]

/-- Entrywise constant term of a matrix of dual numbers. -/
def matrixFirst (G : Matrix ι ι (DualNumber K)) : Matrix ι ι K :=
  G.map TrivSqZeroExt.fst

/-- Entrywise first-order term of a matrix of dual numbers. -/
def matrixSecond (G : Matrix ι ι (DualNumber K)) : Matrix ι ι K :=
  G.map TrivSqZeroExt.snd

section

variable [DecidableEq ι]

@[simp] theorem matrixFirst_one : matrixFirst (1 : Matrix ι ι (DualNumber K)) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [matrixFirst, Matrix.one_apply, h]

@[simp] theorem matrixSecond_one : matrixSecond (1 : Matrix ι ι (DualNumber K)) = 0 := by
  ext i j
  by_cases h : i = j <;> simp [matrixSecond, h]

end

variable [Fintype ι]

theorem matrixFirst_mul (G C : Matrix ι ι (DualNumber K)) :
    matrixFirst (G * C) = matrixFirst G * matrixFirst C := by
  ext i j
  simp [matrixFirst, Matrix.mul_apply, TrivSqZeroExt.fst_sum]

theorem matrixSecond_mul (G C : Matrix ι ι (DualNumber K)) :
    matrixSecond (G * C) = matrixFirst G * matrixSecond C + matrixSecond G * matrixFirst C := by
  ext i j
  simp [matrixFirst, matrixSecond, Matrix.mul_apply, TrivSqZeroExt.snd_sum,
    Finset.sum_add_distrib, mul_comm]

/-- A matrix specializing to the identity and its inverse have opposite
first-order terms. -/
theorem matrixFirst_eq_one_and_matrixSecond_eq_neg_of_mul_eq_one [DecidableEq ι]
    (G C : Matrix ι ι (DualNumber K)) (h : G * C = 1) (hC : matrixFirst C = 1) :
    matrixFirst G = 1 ∧ matrixSecond G = -matrixSecond C := by
  have hG : matrixFirst G = 1 := by
    simpa only [h, matrixFirst_one, hC, mul_one] using (matrixFirst_mul G C).symm
  refine ⟨hG, ?_⟩
  have hsum : matrixSecond C + matrixSecond G = 0 := by
    simpa only [h, matrixSecond_one, hC, hG, mul_one, one_mul] using (matrixSecond_mul G C).symm
  exact eq_neg_iff_add_eq_zero.2 (by simpa only [add_comm] using hsum)

end QtSelection.Macdonald.KernelJet
