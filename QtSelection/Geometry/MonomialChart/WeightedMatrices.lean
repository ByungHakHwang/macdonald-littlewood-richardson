import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Weighted polynomial deformation of a multiplication table

The weights keep every nonzero coefficient in nonnegative degree, so taking
the top part at parameter zero is compatible with matrix products.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart

open Polynomial

variable {ι K : Type*} [CommRing K]

/-- A matrix preserves the indicated filtration up to the shift `d`. -/
def matrixWeightSupported (w : ι → ℕ) (d : ℕ) (A : Matrix ι ι K) : Prop :=
  ∀ i j, A i j ≠ 0 → w i ≤ w j + d

theorem matrixWeightSupported_mul [Fintype ι] (w : ι → ℕ) {d e : ℕ} {A B : Matrix ι ι K}
    (hA : matrixWeightSupported w d A) (hB : matrixWeightSupported w e B) :
    matrixWeightSupported w (d + e) (A * B) := by
  intro i j h
  by_contra hle
  apply h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hij : A i k = 0
  · rw [hij, zero_mul]
  · have hk := hA i k hij
    have hzero : B k j = 0 := by
      by_contra hn
      have hj := hB k j hn
      omega
    rw [hzero, mul_zero]

/-- Multiply each coordinate by the power of the parameter given by its weight difference. -/
def weightedMatrix (w : ι → ℕ) (d : ℕ) (A : Matrix ι ι K) : Matrix ι ι (Polynomial K) :=
  fun i j ↦ Polynomial.C (A i j) * Polynomial.X ^ (w j + d - w i)

@[simp]
theorem weightedMatrix_apply (w : ι → ℕ) (d : ℕ) (A : Matrix ι ι K) (i j : ι) :
    weightedMatrix w d A i j = Polynomial.C (A i j) * Polynomial.X ^ (w j + d - w i) := rfl

/-- The deformation preserves products of weight-supported matrices. -/
theorem weightedMatrix_mul [Fintype ι] (w : ι → ℕ) {d e : ℕ} {A B : Matrix ι ι K}
    (hA : matrixWeightSupported w d A) (hB : matrixWeightSupported w e B) :
    weightedMatrix w (d + e) (A * B) = weightedMatrix w d A * weightedMatrix w e B := by
  apply Matrix.ext
  intro i j
  simp only [weightedMatrix_apply, Matrix.mul_apply, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hAk : A i k = 0
  · simp [hAk]
  · by_cases hBk : B k j = 0
    · simp [hBk]
    · have hi := hA i k hAk
      have hj := hB k j hBk
      rw [map_mul, mul_mul_mul_comm, ← pow_add]
      have hpow : w j + (d + e) - w i = (w k + d - w i) + (w j + e - w k) := by omega
      rw [hpow]

@[simp]
theorem weightedMatrix_one [DecidableEq ι] (w : ι → ℕ) :
    weightedMatrix w 0 (1 : Matrix ι ι K) = 1 := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp
  · simp [Matrix.one_apply_ne h]

theorem matrixWeightSupported_one [DecidableEq ι] (w : ι → ℕ) :
    matrixWeightSupported w 0 (1 : Matrix ι ι K) := by
  intro i j h
  by_cases hEq : i = j
  · simp [hEq]
  · exact (h (Matrix.one_apply_ne hEq)).elim

theorem matrixWeightSupported_pow [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) {d : ℕ} {A : Matrix ι ι K} (hA : matrixWeightSupported w d A) (n : ℕ) :
    matrixWeightSupported w (n * d) (A ^ n) := by
  induction n with
  | zero => simpa using (matrixWeightSupported_one (K := K) w)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact matrixWeightSupported_mul w ih hA

theorem weightedMatrix_pow [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) {d : ℕ} {A : Matrix ι ι K} (hA : matrixWeightSupported w d A) (n : ℕ) :
    weightedMatrix w (n * d) (A ^ n) = weightedMatrix w d A ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul,
      weightedMatrix_mul w (matrixWeightSupported_pow w hA n) hA, ih]

/-- Commutativity of two filtered operators is preserved by the deformation. -/
theorem weightedMatrix_commute [Fintype ι] {w : ι → ℕ} {d e : ℕ} {A B : Matrix ι ι K}
    (hAB : Commute A B) (hA : matrixWeightSupported w d A) (hB : matrixWeightSupported w e B) :
    Commute (weightedMatrix w d A) (weightedMatrix w e B) := by
  change weightedMatrix w d A * weightedMatrix w e B = weightedMatrix w e B * weightedMatrix w d A
  rw [← weightedMatrix_mul w hA hB, ← weightedMatrix_mul w hB hA, hAB.eq, add_comm d e]

@[simp]
theorem weightedMatrix_eval_one (w : ι → ℕ) (d : ℕ) (A : Matrix ι ι K) :
    (weightedMatrix w d A).map (Polynomial.evalRingHom 1) = A := by
  apply Matrix.ext
  intro i j
  simp

/-- At parameter zero only coefficients of exactly the prescribed weight remain. -/
theorem weightedMatrix_eval_zero (w : ι → ℕ) {d : ℕ} {A : Matrix ι ι K}
    (hA : matrixWeightSupported w d A) (i j : ι) :
    ((weightedMatrix w d A).map (Polynomial.evalRingHom 0)) i j =
      if w i = w j + d then A i j else 0 := by
  by_cases hz : A i j = 0
  · simp [hz]
  · have h := hA i j hz
    by_cases heq : w i = w j + d
    · simp [heq]
    · have hp : w j + d - w i ≠ 0 := by omega
      simp [heq, hp]

end QtSelection.Geometry.MonomialChart
