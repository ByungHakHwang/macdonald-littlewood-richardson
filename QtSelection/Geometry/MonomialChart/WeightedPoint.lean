import QtSelection.Geometry.MonomialChart.Representable
import QtSelection.Geometry.MonomialChart.WeightedMatrices

/-!
# Weighted polynomial families in monomial Hilbert charts
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Representable.MatrixPoint

open Matrix Polynomial

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K] {words : ι → ℕ × ℕ}

/-- The weight of a chart word for prescribed coordinate weights. -/
def wordWeight (dx dy : ℕ) (w : ℕ × ℕ) : ℕ := w.1 * dx + w.2 * dy

/-- A filtered multiplication table gives a polynomial family in the same monomial chart. -/
def weightedPolynomialPoint (P : MatrixPoint K words) (dx dy : ℕ) (origin : ι)
    (hOrigin : words origin = (0, 0))
    (hx : matrixWeightSupported (wordWeight dx dy ∘ words) dx P.x)
    (hy : matrixWeightSupported (wordWeight dx dy ∘ words) dy P.y) :
    MatrixPoint (Polynomial K) words where
  x := weightedMatrix (wordWeight dx dy ∘ words) dx P.x
  y := weightedMatrix (wordWeight dx dy ∘ words) dy P.y
  vector := Pi.single origin 1
  commute := weightedMatrix_commute P.commute hx hy
  word_eq j := by
    let w := wordWeight dx dy ∘ words
    change ((weightedMatrix w dx P.x ^ (words j).1 * weightedMatrix w dy P.y ^ (words j).2) *ᵥ
      Pi.single origin 1) = Pi.single j 1
    rw [← weightedMatrix_pow w hx (words j).1, ← weightedMatrix_pow w hy (words j).2,
      ← weightedMatrix_mul w (matrixWeightSupported_pow w hx (words j).1)
        (matrixWeightSupported_pow w hy (words j).2), Matrix.mulVec_single_one]
    have hv : P.vector = Pi.single origin 1 := by simpa [hOrigin] using P.word_eq origin
    have hRaw := P.word_eq j
    rw [hv, Matrix.mulVec_single_one] at hRaw
    funext i
    have hEntry := congrFun hRaw i
    change (P.x ^ (words j).1 * P.y ^ (words j).2) i origin = _ at hEntry
    rw [Matrix.col_apply, weightedMatrix_apply, hEntry]
    by_cases hi : i = j
    · subst i
      simp [w, wordWeight, hOrigin]
    · simp [hi]

/-- The weighted family specializes to the original chart point at parameter one. -/
theorem weightedPolynomialPoint_eval_one (P : MatrixPoint K words) (dx dy : ℕ) (origin : ι)
    (hOrigin : words origin = (0, 0))
    (hx : matrixWeightSupported (wordWeight dx dy ∘ words) dx P.x)
    (hy : matrixWeightSupported (wordWeight dx dy ∘ words) dy P.y) :
    (weightedPolynomialPoint P dx dy origin hOrigin hx hy).map (Polynomial.evalRingHom 1) = P := by
  apply MatrixPoint.ext_data
  · exact weightedMatrix_eval_one _ _ _
  · exact weightedMatrix_eval_one _ _ _
  · have hv : P.vector = Pi.single origin 1 := by simpa [hOrigin] using P.word_eq origin
    rw [hv]
    funext i
    change Polynomial.evalRingHom (1 : K) ((Pi.single origin 1 : ι → Polynomial K) i) = _
    by_cases hi : i = origin <;> simp [hi]

end QtSelection.Geometry.MonomialChart.Representable.MatrixPoint
