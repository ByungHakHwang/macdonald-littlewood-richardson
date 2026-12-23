import QtSelection.Geometry.Punctual.JordanCoordinateSplit
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Change-of-basis matrices for a Jordan form

An invertible Jordan frame identifies the entire space of intertwiners
with the linear Jordan centralizer, without taking a quotient by an orbit.
-/

namespace QtSelection.Geometry.Punctual

open Matrix

variable {ι n K : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
variable [Field K] (s : ι → ℕ)

/-- All linear intertwiners from the prescribed Jordan shift to `X`. -/
def jordanIntertwinerSubmodule (X : Matrix n n K) : Submodule K (Matrix n (JordanCell s) K) :=
  LinearMap.eqLocus (mulLeftLinearMap (R := K) (n := JordanCell s) X)
    (mulRightLinearMap (R := K) (l := n) (jordanShift s))

omit [DecidableEq n] in
theorem mem_jordanIntertwinerSubmodule_iff {X : Matrix n n K}
    {P : Matrix n (JordanCell s) K} : P ∈ jordanIntertwinerSubmodule s X ↔
      X * P = P * jordanShift s := Iff.rfl

variable {s}

/-- The inverse of an invertible intertwiner intertwines in the reverse direction. -/
theorem jordanInverse_intertwines {X : Matrix n n K} {P : Matrix n (JordanCell s) K}
    {Q : Matrix (JordanCell s) n K} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hP : X * P = P * jordanShift s) : Q * X = jordanShift s * Q := by
  calc
    _ = (Q * X) * (P * Q) := by rw [hPQ, Matrix.mul_one]
    _ = (Q * (X * P)) * Q := by simp only [Matrix.mul_assoc]
    _ = jordanShift s * Q := by
      rw [hP, ← Matrix.mul_assoc Q P, hQP, Matrix.one_mul]

/-- Multiplication by any invertible Jordan frame identifies the centralizer
and the space of all intertwining matrices. -/
def jordanIntertwinerEquiv {X : Matrix n n K} (P : Matrix n (JordanCell s) K)
    (Q : Matrix (JordanCell s) n K) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hP : X * P = P * jordanShift s) :
    jordanCentralizer K s ≃ₗ[K] jordanIntertwinerSubmodule s X where
  toFun Y := ⟨P * Y.val, mem_jordanIntertwinerSubmodule_iff s |>.mpr (by
    have hY := mem_jordanCentralizer_iff.mp Y.property
    rw [← Matrix.mul_assoc X, hP, Matrix.mul_assoc, hY.eq, ← Matrix.mul_assoc])⟩
  invFun M := ⟨Q * M.val, mem_jordanCentralizer_iff.mpr (by
    change jordanShift s * (Q * M.val) = (Q * M.val) * jordanShift s
    have hM := (mem_jordanIntertwinerSubmodule_iff s).mp M.property
    rw [← Matrix.mul_assoc (jordanShift s), ← jordanInverse_intertwines hPQ hQP hP,
      Matrix.mul_assoc, hM, ← Matrix.mul_assoc])⟩
  left_inv Y := Subtype.ext (by
    change Q * (P * Y.val) = Y.val
    rw [← Matrix.mul_assoc Q, hQP, Matrix.one_mul])
  right_inv M := Subtype.ext (by
    change P * (Q * M.val) = M.val
    rw [← Matrix.mul_assoc P, hPQ, Matrix.one_mul])
  map_add' A B := Subtype.ext (Matrix.mul_add _ _ _)
  map_smul' a A := Subtype.ext (Matrix.mul_smul _ _ _)

/-- The number of independent matrix coordinates of the intertwiner space. -/
theorem finrank_jordanIntertwiner_of_invertible {X : Matrix n n K}
    (P : Matrix n (JordanCell s) K) (Q : Matrix (JordanCell s) n K)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hP : X * P = P * jordanShift s) :
    Module.finrank K (jordanIntertwinerSubmodule s X) = Fintype.card (JordanCoordinate s) := by
  rw [← (jordanIntertwinerEquiv P Q hPQ hQP hP).finrank_eq,
    (jordanCentralizerCoordinateEquiv K s).finrank_eq, Module.finrank_pi]

omit [DecidableEq ι] in
/-- A rectangular matrix between equally sized bases with a right inverse
has nonzero determinant after reindexing its columns. -/
theorem det_submatrix_ne_zero_of_rightInverse (e : n ≃ JordanCell s)
    {P : Matrix n (JordanCell s) K} {Q : Matrix (JordanCell s) n K} (hPQ : P * Q = 1) :
    (P.submatrix id e).det ≠ 0 := by
  have h : (P.submatrix id e) * (Q.submatrix e id) = 1 := by
    rw [Matrix.submatrix_mul_equiv, hPQ, Matrix.submatrix_id_id]
  have hDet : (P.submatrix id e).det * (Q.submatrix e id).det = 1 := by
    rw [← Matrix.det_mul, h, Matrix.det_one]
  intro h0
  rw [h0, zero_mul] at hDet
  exact zero_ne_one hDet

/-- Recover rectangular inverse matrices from the determinant of a
reindexed square matrix. -/
theorem exists_rectangular_inverse_of_det_ne_zero (e : n ≃ JordanCell s)
    (P : Matrix n (JordanCell s) K) (hP : (P.submatrix id e).det ≠ 0) :
    ∃ Q : Matrix (JordanCell s) n K, P * Q = 1 ∧ Q * P = 1 := by
  let B := P.submatrix id e
  let U : (Matrix n n K)ˣ := Matrix.nonsingInvUnit B (isUnit_iff_ne_zero.mpr hP)
  let Q := (↑U⁻¹ : Matrix n n K).submatrix e.symm id
  have hQ : Q.submatrix e id = (↑U⁻¹ : Matrix n n K) := by
    rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Function.comp_id, Matrix.submatrix_id_id]
  refine ⟨Q, ?_, ?_⟩
  · have h : (P * Q).submatrix id id = (1 : Matrix n n K) := by
      rw [← Matrix.submatrix_mul_equiv P Q id e id, hQ]
      exact U.mul_inv
    simpa only [Matrix.submatrix_id_id] using h
  · have h : (Q * P).submatrix e e = (1 : Matrix n n K) := by
      rw [Matrix.submatrix_mul Q P e id e Function.bijective_id, hQ]
      exact U.inv_mul
    ext i j : 1
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    have he := congrArg (fun T : Matrix n n K ↦ T i j) h
    change (Q * P) (e i) (e j) = (1 : Matrix n n K) i j at he
    simpa only [Matrix.one_apply, e.injective.eq_iff] using he

/-- Conjugating by rectangular inverse matrices, between two index types. -/
def rectangularConjugate (P : Matrix n (JordanCell s) K) (Q : Matrix (JordanCell s) n K)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    Matrix n n K →+* Matrix (JordanCell s) (JordanCell s) K where
  toFun A := Q * A * P
  map_zero' := by rw [Matrix.mul_zero, Matrix.zero_mul]
  map_one' := by rw [Matrix.mul_one, hQP]
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_mul' A B := by
    calc
      _ = Q * A * B * P := by simp only [Matrix.mul_assoc]
      _ = Q * A * (P * Q) * B * P := by rw [hPQ, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]

/-- An intertwining frame recovers the original matrix from the Jordan shift. -/
theorem eq_jordan_of_intertwines {X : Matrix n n K} {P : Matrix n (JordanCell s) K}
    {Q : Matrix (JordanCell s) n K} (hPQ : P * Q = 1) (hP : X * P = P * jordanShift s) :
    X = P * jordanShift s * Q := by
  rw [← hP, Matrix.mul_assoc, hPQ, Matrix.mul_one]

/-- Conjugating the original operator by a Jordan frame gives the shift. -/
theorem rectangularConjugate_eq_jordanShift {X : Matrix n n K} {P : Matrix n (JordanCell s) K}
    {Q : Matrix (JordanCell s) n K} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hP : X * P = P * jordanShift s) : rectangularConjugate P Q hPQ hQP X = jordanShift s := by
  change Q * X * P = jordanShift s
  rw [Matrix.mul_assoc, hP, ← Matrix.mul_assoc Q, hQP, Matrix.one_mul]

/-- A commuting matrix expressed in a Jordan frame lies in the Jordan centralizer. -/
def jordanCentralizerOfIntertwines {X Y : Matrix n n K} {P : Matrix n (JordanCell s) K}
    {Q : Matrix (JordanCell s) n K} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hP : X * P = P * jordanShift s) (hXY : Commute X Y) : jordanCentralizer K s :=
  ⟨rectangularConjugate P Q hPQ hQP Y, mem_jordanCentralizer_iff.mpr (by
    have h := hXY.map (rectangularConjugate P Q hPQ hQP)
    rwa [rectangularConjugate_eq_jordanShift hPQ hQP hP] at h)⟩

/-- Recover a matrix from its entries in the rectangular frame. -/
theorem eq_rectangularConjugate {A : Matrix n n K} {P : Matrix n (JordanCell s) K}
    {Q : Matrix (JordanCell s) n K} (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    A = P * rectangularConjugate P Q hPQ hQP A * Q := by
  change A = P * (Q * A * P) * Q
  rw [← Matrix.mul_assoc P (Q * A), ← Matrix.mul_assoc P Q, hPQ, Matrix.one_mul,
    Matrix.mul_assoc A, hPQ, Matrix.mul_one]

omit [DecidableEq ι] in
/-- Recover a vector from its entries in the rectangular frame. -/
theorem eq_rectangularFrameVector (v : n → K) {P : Matrix n (JordanCell s) K}
    {Q : Matrix (JordanCell s) n K} (hPQ : P * Q = 1) :
    v = P *ᵥ (Q *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]

end QtSelection.Geometry.Punctual
