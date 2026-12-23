import QtSelection.Geometry.MonomialChart.Representable.Scaling
import QtSelection.Geometry.MonomialChart.WeightedPoint

/-!
# Weighted matrix deformations away from the parameter zero
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart

open Polynomial

variable {ι K : Type*} [CommRing K]

/-- With the target basis weight restored, every matrix coefficient has its source degree. -/
theorem weightedMatrix_mul_X_pow (w : ι → ℕ) {d : ℕ} {A : Matrix ι ι K}
    (hA : matrixWeightSupported w d A) (i j : ι) :
    Polynomial.X ^ w i * weightedMatrix w d A i j =
      Polynomial.C (A i j) * Polynomial.X ^ (w j + d) := by
  by_cases h : A i j = 0
  · simp [h]
  · have hd : w i + (w j + d - w i) = w j + d := by obtain hs := hA i j h; omega
    rw [weightedMatrix_apply]
    calc
      _ = Polynomial.C (A i j) * Polynomial.X ^ (w i + (w j + d - w i)) := by
        rw [pow_add]
        ac_rfl
      _ = _ := congrArg (fun t ↦ Polynomial.C (A i j) * Polynomial.X ^ t) hd

/-- Evaluating at a unit rescales the coordinate operator and changes its basis diagonally. -/
theorem weightedMatrix_eval_unit (w : ι → ℕ) {d : ℕ} {A : Matrix ι ι K}
    (hA : matrixWeightSupported w d A) (u : Kˣ) (i j : ι) :
    ((weightedMatrix w d A).map (Polynomial.evalRingHom (u : K))) i j =
      (↑(u⁻¹) : K) ^ w i * A i j * (u : K) ^ (w j + d) := by
  let f := Polynomial.evalRingHom (u : K)
  have hScale : (u : K) ^ w i * f (weightedMatrix w d A i j) = A i j * (u : K) ^ (w j + d) := by
    simpa [f] using congrArg f (weightedMatrix_mul_X_pow w hA i j)
  change f (weightedMatrix w d A i j) = _
  calc
    _ = (↑(u⁻¹) : K) ^ w i * ((u : K) ^ w i * f (weightedMatrix w d A i j)) := by
      rw [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
    _ = _ := by rw [hScale, mul_assoc]

open Representable

variable [Fintype ι] [DecidableEq ι] {words : ι → ℕ × ℕ}

private theorem wordScale_weight (u : Kˣ) (dx dy : ℕ) (e : ℕ × ℕ) :
    wordScale (u ^ dx) (u ^ dy) e = u ^ MatrixPoint.wordWeight dx dy e := by
  simp [wordScale, MatrixPoint.wordWeight, pow_add, pow_mul, Nat.mul_comm]

/-- Every unit parameter in the weighted family is in the coordinate-scaling orbit of the original point. -/
theorem weightedPolynomialPoint_eval_unit (P : MatrixPoint K words) (dx dy : ℕ) (u : Kˣ) (origin : ι)
    (hOrigin : words origin = (0, 0))
    (hx : matrixWeightSupported (MatrixPoint.wordWeight dx dy ∘ words) dx P.x)
    (hy : matrixWeightSupported (MatrixPoint.wordWeight dx dy ∘ words) dy P.y) :
    (P.weightedPolynomialPoint dx dy origin hOrigin hx hy).map (Polynomial.evalRingHom (u : K)) =
      P.rescaleChart (u ^ dx) (u ^ dy) := by
  let w := MatrixPoint.wordWeight dx dy ∘ words
  apply MatrixPoint.ext_data
  · apply Matrix.ext
    intro i j
    change ((weightedMatrix w dx P.x).map (Polynomial.evalRingHom (u : K))) i j = _
    rw [weightedMatrix_eval_unit w hx, MatrixPoint.rescaleChart_x, wordScale_weight, wordScale_weight]
    simp only [w, Function.comp_apply, Units.inv_pow_eq_pow_inv, Units.val_pow_eq_pow_val, pow_add]
    ring
  · apply Matrix.ext
    intro i j
    change ((weightedMatrix w dy P.y).map (Polynomial.evalRingHom (u : K))) i j = _
    rw [weightedMatrix_eval_unit w hy, MatrixPoint.rescaleChart_y, wordScale_weight, wordScale_weight]
    simp only [w, Function.comp_apply, Units.inv_pow_eq_pow_inv, Units.val_pow_eq_pow_val, pow_add]
    ring
  · have hv : P.vector = Pi.single origin 1 := by simpa [hOrigin] using P.word_eq origin
    funext i
    rw [MatrixPoint.rescaleChart_vector, hv]
    change Polynomial.evalRingHom (u : K) ((Pi.single origin 1 : ι → Polynomial K) i) = _
    by_cases hi : i = origin
    · subst i
      simp [wordScale, hOrigin]
    · simp [hi]

end QtSelection.Geometry.MonomialChart
