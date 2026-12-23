import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing

/-!
# Trace of the commutator obstruction over a square-zero extension

If two matrices commute after reduction along a square-zero extension, the
commutator of the lifts has trace pairing zero against every word in the two
matrices, provided the relevant positive integers are invertible.
-/

namespace QtSelection.Geometry.TraceBridge

variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem matrix_mul_eq_zero_of_squareZero (f : R →+* S)
    (hf : ∀ r s : R, f r = 0 → f s = 0 → r * s = 0)
    {A B : Matrix ι ι R} (hA : A.map f = 0) (hB : B.map f = 0) : A * B = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  exact hf _ _ (congrFun (congrFun hA i) k) (congrFun (congrFun hB k) j)

variable (f : R →+* S)
variable (hf : ∀ r s : R, f r = 0 → f s = 0 → r * s = 0)
variable {X Y : Matrix ι ι R} (hXY : Commute (X.map f) (Y.map f))

local notation "D" => (X * Y - Y * X)

include hf hXY

private theorem trace_word_mul_commutator_mul_pow (a b d : ℕ) :
    Matrix.trace (X ^ a * Y ^ b * D * Y ^ d) = Matrix.trace (X ^ a * Y ^ (b + d) * D) := by
  have hD : (X * Y - Y * X).map f = 0 := by
    change f.mapMatrix (X * Y - Y * X) = 0
    rw [map_sub, map_mul, map_mul]
    exact sub_eq_zero.mpr hXY.eq
  have he : (Y ^ d * (X ^ a * Y ^ b) - X ^ a * Y ^ (b + d)).map f = 0 := by
    change f.mapMatrix (Y ^ d * (X ^ a * Y ^ b) - X ^ a * Y ^ (b + d)) = 0
    simp only [map_sub, map_mul, map_pow]
    change (Y.map f) ^ d * ((X.map f) ^ a * (Y.map f) ^ b) -
      (X.map f) ^ a * (Y.map f) ^ (b + d) = 0
    rw [← mul_assoc, (hXY.pow_pow a d).symm.eq, mul_assoc, ← pow_add, add_comm d b, sub_self]
  have h := matrix_mul_eq_zero_of_squareZero f hf he hD
  rw [sub_mul, sub_eq_zero] at h
  rw [Matrix.trace_mul_comm (X ^ a * Y ^ b * D), ← mul_assoc, h]

private theorem trace_commutator_pow (a b d : ℕ) :
    Matrix.trace (X ^ a * (X * Y ^ (b + 1) - Y ^ (b + 1) * X) * Y ^ d) =
      (b + 1) • Matrix.trace (X ^ a * Y ^ (b + d) * D) := by
  induction b generalizing d with
  | zero =>
      simpa only [zero_add, pow_zero, pow_one, mul_one, one_nsmul] using
        trace_word_mul_commutator_mul_pow f hf hXY a 0 d
  | succ b ih =>
      have hcomm : X * Y ^ (b + 1 + 1) - Y ^ (b + 1 + 1) * X =
          (X * Y ^ (b + 1) - Y ^ (b + 1) * X) * Y + Y ^ (b + 1) * D := by
        rw [pow_succ Y (b + 1)]
        noncomm_ring
      have hfirst : X ^ a * ((X * Y ^ (b + 1) - Y ^ (b + 1) * X) * Y) * Y ^ d =
          X ^ a * (X * Y ^ (b + 1) - Y ^ (b + 1) * X) * Y ^ (d + 1) := by
        rw [pow_succ' Y d]
        simp only [mul_assoc]
      have hsecond : X ^ a * (Y ^ (b + 1) * D) * Y ^ d = X ^ a * Y ^ (b + 1) * D * Y ^ d := by
        simp only [mul_assoc]
      rw [hcomm, mul_add, add_mul, Matrix.trace_add, hfirst, ih, hsecond,
        trace_word_mul_commutator_mul_pow f hf hXY, show b + (d + 1) = b + 1 + d by omega]
      simp only [add_nsmul, one_nsmul]

/-- After square-zero reduction, the trace obstruction of the word `X^a Y^b`
is killed by `b + 1`. -/
theorem nsmul_trace_word_mul_commutator_eq_zero (a b : ℕ) :
    (b + 1) • Matrix.trace (X ^ a * Y ^ b * D) = 0 := by
  have h := trace_commutator_pow f hf hXY a b 0
  rw [add_zero, pow_zero, mul_one] at h
  have hXX : X ^ a * X = X * X ^ a := ((Commute.refl X).pow_left a).eq
  rw [← h, mul_sub, ← mul_assoc, hXX, mul_assoc X, ← mul_assoc (X ^ a), Matrix.trace_sub,
    Matrix.trace_mul_comm X, sub_self]

/-- When `b + 1` is invertible, the commutator is orthogonal under trace to
the word `X^a Y^b`. -/
theorem trace_word_mul_commutator_eq_zero (a b : ℕ) (hb : IsUnit (b + 1 : R)) :
    Matrix.trace (X ^ a * Y ^ b * D) = 0 := by
  have h := nsmul_trace_word_mul_commutator_eq_zero f hf hXY a b
  rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
  exact (hb.mul_left_cancel (h.trans (mul_zero _).symm))

end QtSelection.Geometry.TraceBridge
