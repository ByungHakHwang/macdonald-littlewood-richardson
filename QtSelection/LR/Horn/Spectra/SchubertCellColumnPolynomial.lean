import QtSelection.LR.Horn.Spectra.SchubertFramePolynomial

/-!
# Polynomial normalized columns of a Schubert cell

These polynomials record the image-plane columns that occur in a frame
parameter chart. They are normalized at the designated pivots.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ} {σ : Type*}

/-- Polynomial columns of the cell, ordered by the pivot positions. -/
def schubertCellColumnPolynomial (T : Finset (Fin n)) (hT : T.card = p)
    (v : SchubertFreeEntry T → σ) : Matrix (Fin n) (Fin p) (MvPolynomial σ ℂ) :=
  Matrix.of fun j i ↦
    let k : T := T.orderIsoOfFin hT i
    if hj : j ∈ T then MvPolynomial.C ((Pi.single k 1 : T → ℂ) ⟨j,hj⟩)
    else if hl : j < k.val then MvPolynomial.X (v ⟨(j,k), hj, hl⟩) else 0

/-- Evaluation gives the usual normalized columns in ascending order. -/
theorem eval_schubertCellColumnPolynomial (T : Finset (Fin n)) (hT : T.card = p)
    (v : SchubertFreeEntry T → σ) (z : σ → ℂ) :
    (schubertCellColumnPolynomial T hT v).map (MvPolynomial.eval z) =
      (schubertCellMatrix T (z ∘ v)).submatrix id (T.orderIsoOfFin hT) := by
  apply Matrix.ext
  intro j i
  by_cases hj : j ∈ T
  · simp [schubertCellColumnPolynomial, schubertCellMatrix, hj]
  · by_cases hlt : j < T.orderEmbOfFin hT i
    · simp [schubertCellColumnPolynomial, schubertCellMatrix, hj, hlt]
      rfl
    · simp [schubertCellColumnPolynomial, schubertCellMatrix, hj, hlt]

theorem eval_schubertCellColumnPolynomial_pivot (T : Finset (Fin n)) (hT : T.card = p)
    (v : SchubertFreeEntry T → σ) (z : σ → ℂ) :
    ((schubertCellColumnPolynomial T hT v).map (MvPolynomial.eval z)).submatrix (T.orderEmbOfFin hT) id = 1 := by
  rw [eval_schubertCellColumnPolynomial]
  apply Matrix.ext
  intro i j
  change schubertCellMatrix T (z ∘ v) (T.orderIsoOfFin hT i).val (T.orderIsoOfFin hT j) = _
  rw [schubertCellMatrix_pivot]
  simp [Pi.single_apply, Matrix.one_apply]

theorem eval_schubertCellColumnPolynomial_above (T : Finset (Fin n)) (hT : T.card = p)
    (v : SchubertFreeEntry T → σ) (z : σ → ℂ) (j : Fin p) (i : Fin n) (hi : T.orderEmbOfFin hT j < i) :
    MvPolynomial.eval z (schubertCellColumnPolynomial T hT v i j) = 0 := by
  change ((schubertCellColumnPolynomial T hT v).map (MvPolynomial.eval z)) i j = 0
  rw [eval_schubertCellColumnPolynomial]
  exact schubertCellMatrix_above T (z ∘ v) (T.orderIsoOfFin hT j) i hi

end QtSelection.LR.Horn
