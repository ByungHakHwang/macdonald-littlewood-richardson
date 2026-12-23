import QtSelection.Geometry.Column.LengthThreeClassification

/-!
# Multiplication operators for the length-three hook

The ordered basis is `1, x, y`. Commutativity determines the constant
coefficients of `x², xy, y²` from the other six coefficients.
-/

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart.Representable
open scoped Matrix

/-- The monomial words of the hook, ordered as `1,x,y`. -/
def lengthThreeHookWords : Fin 3 → ℕ × ℕ := ![(0, 0), (1, 0), (0, 1)]

variable {R T : Type*} [CommRing R] [CommRing T]

/-- The normal form for multiplication by the first coordinate. -/
def lengthThreeHookX (a : Fin 6 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, a 2 * a 1 + a 3 ^ 2 - a 0 * a 3 - a 1 * a 5, a 1 * a 4 - a 3 * a 2;
     1, a 0, a 2;
     0, a 1, a 3]

/-- The normal form for multiplication by the second coordinate. -/
def lengthThreeHookY (a : Fin 6 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, a 1 * a 4 - a 3 * a 2, a 2 ^ 2 + a 3 * a 4 - a 0 * a 4 - a 2 * a 5;
     0, a 2, a 4;
     1, a 3, a 5]

theorem lengthThreeHook_commute (a : Fin 6 → R) :
    Commute (lengthThreeHookX a) (lengthThreeHookY a) := by
  change lengthThreeHookX a * lengthThreeHookY a = lengthThreeHookY a * lengthThreeHookX a
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, lengthThreeHookX, lengthThreeHookY] <;> ring

/-- A choice of six coefficients gives a hook chart point. -/
def lengthThreeHookPoint (a : Fin 6 → R) : MatrixPoint R lengthThreeHookWords where
  x := lengthThreeHookX a
  y := lengthThreeHookY a
  vector := Pi.single 0 1
  commute := lengthThreeHook_commute a
  word_eq i := by
    fin_cases i
    · change ((lengthThreeHookX a) ^ 0 * (lengthThreeHookY a) ^ 0) *ᵥ Pi.single 0 1 = _
      simp only [pow_zero, mul_one, Matrix.one_mulVec]
      rfl
    · change ((lengthThreeHookX a) ^ 1 * (lengthThreeHookY a) ^ 0) *ᵥ Pi.single 0 1 = _
      rw [pow_one, pow_zero, mul_one, Matrix.mulVec_single_one]
      funext j
      fin_cases j <;> simp [Matrix.col_apply, lengthThreeHookX]
    · change ((lengthThreeHookX a) ^ 0 * (lengthThreeHookY a) ^ 1) *ᵥ Pi.single 0 1 = _
      rw [pow_zero, pow_one, one_mul, Matrix.mulVec_single_one]
      funext j
      fin_cases j <;> simp [Matrix.col_apply, lengthThreeHookY]

/-- Read the free coefficients in the order used in the matrices. -/
def lengthThreeHookCoefficients (P : MatrixPoint R lengthThreeHookWords) : Fin 6 → R :=
  ![P.x 1 1, P.x 2 1, P.x 1 2, P.x 2 2, P.y 1 2, P.y 2 2]

@[simp]
theorem lengthThreeHookCoefficients_point (a : Fin 6 → R) :
    lengthThreeHookCoefficients (lengthThreeHookPoint a) = a := by
  funext i
  fin_cases i <;> rfl

@[simp]
theorem lengthThreeHookCoefficients_map (f : R →+* T) (P : MatrixPoint R lengthThreeHookWords) :
    lengthThreeHookCoefficients (P.map f) = f ∘ lengthThreeHookCoefficients P := by
  funext i
  fin_cases i <;> rfl

private theorem hookPoint_vector (P : MatrixPoint R lengthThreeHookWords) :
    P.vector = Pi.single 0 1 := by
  have h := P.word_eq 0
  change (P.x ^ 0 * P.y ^ 0) *ᵥ P.vector = Pi.single 0 1 at h
  simpa only [pow_zero, mul_one, Matrix.one_mulVec] using h

/-- The six-parameter matrices recover every hook chart point. -/
theorem lengthThreeHookPoint_coefficients (P : MatrixPoint R lengthThreeHookWords) :
    lengthThreeHookPoint (lengthThreeHookCoefficients P) = P := by
  have hv := hookPoint_vector P
  have hx := P.word_eq 1
  change (P.x ^ 1 * P.y ^ 0) *ᵥ P.vector = Pi.single 1 1 at hx
  rw [hv, pow_one, pow_zero, mul_one, Matrix.mulVec_single_one] at hx
  have hy := P.word_eq 2
  change (P.x ^ 0 * P.y ^ 1) *ᵥ P.vector = Pi.single 2 1 at hy
  rw [hv, pow_zero, pow_one, one_mul, Matrix.mulVec_single_one] at hy
  have hx0 (i : Fin 3) : P.x i 0 = (Pi.single 1 1 : Fin 3 → R) i := congrFun hx i
  have hy0 (i : Fin 3) : P.y i 0 = (Pi.single 2 1 : Fin 3 → R) i := congrFun hy i
  have hxy : P.x.col 2 = P.y.col 1 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) R ↦ M *ᵥ (Pi.single 0 1)) P.commute.eq
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_single_one, Matrix.mulVec_single_one, hx, hy,
      Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
    exact h
  have hy1 (i : Fin 3) : P.y i 1 = P.x i 2 := (congrFun hxy i).symm
  have hcross : P.x 0 2 = P.x 2 1 * P.y 1 2 - P.x 2 2 * P.x 1 2 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) R ↦ M 1 1) P.commute.eq
    simp [Matrix.mul_apply, Fin.sum_univ_three, hx0, hy0, hy1] at h
    linear_combination h
  have hxx : P.x 0 1 = P.x 1 2 * P.x 2 1 + P.x 2 2 ^ 2 -
      P.x 1 1 * P.x 2 2 - P.x 2 1 * P.y 2 2 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) R ↦ M 2 1) P.commute.eq
    simp [Matrix.mul_apply, Fin.sum_univ_three, hx0, hy0, hy1] at h
    linear_combination -h
  have hyy : P.y 0 2 = P.x 1 2 ^ 2 + P.x 2 2 * P.y 1 2 -
      P.x 1 1 * P.y 1 2 - P.x 1 2 * P.y 2 2 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) R ↦ M 1 2) P.commute.eq
    simp [Matrix.mul_apply, Fin.sum_univ_three, hx0, hy0, hy1] at h
    linear_combination h
  apply MatrixPoint.ext_data
  · change lengthThreeHookX (lengthThreeHookCoefficients P) = P.x
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lengthThreeHookX, lengthThreeHookCoefficients, hx0, hxx, hcross]
  · change lengthThreeHookY (lengthThreeHookCoefficients P) = P.y
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lengthThreeHookY, lengthThreeHookCoefficients, hy0, hy1, hcross, hyy]
  · exact hv.symm

/-- Hook chart points are represented by six freely chosen coefficients. -/
def lengthThreeHookPointEquiv : MatrixPoint R lengthThreeHookWords ≃ (Fin 6 → R) where
  toFun := lengthThreeHookCoefficients
  invFun := lengthThreeHookPoint
  left_inv := lengthThreeHookPoint_coefficients
  right_inv := lengthThreeHookCoefficients_point

end QtSelection.Geometry.Column
