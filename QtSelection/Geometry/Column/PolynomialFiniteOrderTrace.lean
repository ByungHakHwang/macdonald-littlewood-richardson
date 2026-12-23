import Mathlib.LinearAlgebra.Trace

/-!
# Constancy of the trace of a finite-order polynomial endomorphism

Differentiating the trace of a matrix power gives the usual power rule
because the trace is cyclic. A positive finite order then forces the
trace derivative to vanish in characteristic zero.
-/

noncomputable section

namespace QtSelection.Geometry.Column

variable {K : Type*} [Field K]

private def matrixDerivative {ι : Type*} (M : Matrix ι ι (Polynomial K)) :
    Matrix ι ι (Polynomial K) :=
  fun i j ↦ Polynomial.derivative (M i j)

section Matrix

variable {ι : Type*} [Fintype ι]

private theorem matrixDerivative_mul (M N : Matrix ι ι (Polynomial K)) :
    matrixDerivative (M * N) = matrixDerivative M * N + M * matrixDerivative N := by
  ext i j
  simp only [matrixDerivative, Matrix.mul_apply, Matrix.add_apply, map_sum, Polynomial.derivative_mul]
  rw [Finset.sum_add_distrib]

private theorem derivative_matrixTrace (M : Matrix ι ι (Polynomial K)) :
    Polynomial.derivative M.trace = (matrixDerivative M).trace := by
  simp only [Matrix.trace, Matrix.diag, map_sum, matrixDerivative]

variable [DecidableEq ι]

private theorem trace_mul_matrixDerivative_pow (M : Matrix ι ι (Polynomial K)) (n k : ℕ) :
    Matrix.trace (M ^ k * matrixDerivative (M ^ (n + 1))) =
      (n + 1 : Polynomial K) * Matrix.trace (M ^ (k + n) * matrixDerivative M) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    have hcycle :
        Matrix.trace (M ^ k * (matrixDerivative (M ^ (n + 1)) * M)) =
          Matrix.trace (M ^ (k + 1) * matrixDerivative (M ^ (n + 1))) := by
      rw [← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, ← pow_succ']
    have hpow : M ^ k * (M ^ (n + 1) * matrixDerivative M) =
        M ^ (k + (n + 1)) * matrixDerivative M := by
      rw [← mul_assoc, ← pow_add]
    rw [pow_succ M (n + 1), matrixDerivative_mul, mul_add, Matrix.trace_add,
      hcycle, hpow, ih]
    rw [show k + 1 + n = k + (n + 1) by omega]
    rw [Nat.cast_succ]
    ring

/-- A positive finite-order polynomial matrix has constant trace. -/
theorem matrixTrace_eq_C_of_pow_eq_one [CharZero K] (M : Matrix ι ι (Polynomial K))
    {m : ℕ} (hm : 0 < m) (hM : M ^ m = 1) :
    M.trace = Polynomial.C (M.trace.coeff 0) := by
  have h := trace_mul_matrixDerivative_pow M m 0
  rw [zero_add, pow_zero, one_mul, pow_succ, hM, one_mul, one_mul] at h
  let p := (matrixDerivative M).trace
  change p = (m + 1 : Polynomial K) * p at h
  have hzero : (m : Polynomial K) * p = 0 := by
    calc
      (m : Polynomial K) * p = (m + 1 : Polynomial K) * p - p := by ring
      _ = 0 := by rw [← h, sub_self]
  apply Polynomial.eq_C_of_derivative_eq_zero
  rw [derivative_matrixTrace]
  exact (mul_eq_zero.mp hzero).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))

end Matrix

/-- A finite-order linear endomorphism of a finite free polynomial module
has a trace in the constant coefficient field. -/
theorem polynomial_trace_eq_C_of_pow_eq_one [CharZero K]
    {V : Type*} [AddCommGroup V] [Module (Polynomial K) V] [Module.Free (Polynomial K) V]
    [Module.Finite (Polynomial K) V] (f : Module.End (Polynomial K) V)
    {m : ℕ} (hm : 0 < m) (hf : f ^ m = 1) :
    LinearMap.trace (Polynomial K) V f =
      Polynomial.C ((LinearMap.trace (Polynomial K) V f).coeff 0) := by
  classical
  let ι := Module.Free.ChooseBasisIndex (Polynomial K) V
  let _ : Fintype ι := Fintype.ofFinite ι
  let b := Module.Free.chooseBasis (Polynomial K) V
  let e := LinearMap.toMatrixAlgEquiv b
  have hmatrix : (e f) ^ m = 1 := by
    rw [← map_pow, hf, map_one]
  rw [LinearMap.trace_eq_matrix_trace (Polynomial K) b]
  exact matrixTrace_eq_C_of_pow_eq_one (e f) hm hmatrix

/-- For a finite-order polynomial endomorphism, the traces after evaluation
at any two parameters are the same. -/
theorem eval_polynomial_trace_eq_of_pow_eq_one [CharZero K]
    {V : Type*} [AddCommGroup V] [Module (Polynomial K) V] [Module.Free (Polynomial K) V]
    [Module.Finite (Polynomial K) V] (f : Module.End (Polynomial K) V)
    {m : ℕ} (hm : 0 < m) (hf : f ^ m = 1) (a b : K) :
    (LinearMap.trace (Polynomial K) V f).eval a =
      (LinearMap.trace (Polynomial K) V f).eval b := by
  rw [polynomial_trace_eq_C_of_pow_eq_one f hm hf, Polynomial.eval_C, Polynomial.eval_C]

end QtSelection.Geometry.Column
