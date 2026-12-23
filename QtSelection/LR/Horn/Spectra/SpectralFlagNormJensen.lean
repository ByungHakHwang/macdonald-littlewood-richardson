import Mathlib.Analysis.Matrix.Spectrum

/-!
# Determinant Jensen inequality for an orthonormal frame

Diagonalize the compression of the exponential. Each diagonal entry in
the new frame then satisfies scalar Jensen, and summing the exponents
recovers the original trace by unitary invariance.
-/

noncomputable section

open Matrix
open scoped Matrix ComplexConjugate

namespace QtSelection.LR.Horn

variable {n k : Type*} [Fintype n] [DecidableEq n]

/-- Compress a real diagonal operator to the columns of a matrix. -/
def diagonalCompression (U : Matrix n k ℂ) (h : n → ℝ) : Matrix k k ℂ :=
  Uᴴ * Matrix.diagonal (fun i ↦ (h i : ℂ)) * U

/-- Each diagonal of a compression is the corresponding weighted sum of
the ambient diagonal entries. -/
theorem re_diagonalCompression_apply (U : Matrix n k ℂ) (h : n → ℝ) (j : k) :
    (diagonalCompression U h j j).re = ∑ i, ‖U i j‖ ^ 2 * h i := by
  unfold diagonalCompression
  rw [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  change ((conj (U i j) * (h i : ℂ)) * U i j).re = _
  rw [show (conj (U i j) * (h i : ℂ)) * U i j = (U i j * conj (U i j)) * (h i : ℂ) by ring,
    Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem isHermitian_diagonalCompression (U : Matrix n k ℂ) (h : n → ℝ) :
    (diagonalCompression U h).IsHermitian := by
  apply Matrix.isHermitian_conjTranspose_mul_mul
  exact Matrix.isHermitian_diagonal_iff.mpr fun i ↦ Complex.conj_ofReal (h i)

variable [Fintype k]

private theorem diagonalCompression_right_mul (U : Matrix n k ℂ) (D : Matrix k k ℂ) (h : n → ℝ) :
    diagonalCompression (U * D) h = Dᴴ * diagonalCompression U h * D := by
  simp only [diagonalCompression, Matrix.conjTranspose_mul, Matrix.mul_assoc]

variable [DecidableEq k]

omit [Fintype k] in
private theorem sum_col_norm_sq_eq_one (U : Matrix n k ℂ) (hU : Uᴴ * U = 1) (j : k) :
    (∑ i, ‖U i j‖ ^ 2) = 1 := by
  have h := re_diagonalCompression_apply U (fun _ ↦ 1) j
  simpa [diagonalCompression, Matrix.diagonal_one, hU] using h.symm

/-- Determinant Jensen in exponential form. The real part of the
determinant is bounded below by the exponential of the compressed trace. -/
theorem exp_trace_le_det_diagonalCompression_exp (U : Matrix n k ℂ)
    (hU : Uᴴ * U = 1) (h : n → ℝ) (t : ℝ) :
    Real.exp (t * (diagonalCompression U h).trace.re) ≤
      (diagonalCompression U (fun i ↦ Real.exp (t * h i))).det.re := by
  let g (i : n) := Real.exp (t * h i)
  let G := diagonalCompression U g
  let hG := isHermitian_diagonalCompression U g
  let D : Matrix k k ℂ := hG.eigenvectorUnitary
  let V := U * D
  have hAdjD : Dᴴ * D = 1 := Unitary.coe_star_mul_self hG.eigenvectorUnitary
  have hDAdj : D * Dᴴ = 1 := Unitary.coe_mul_star_self hG.eigenvectorUnitary
  have hV : Vᴴ * V = 1 := by
    change (U * D)ᴴ * (U * D) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U D, hU, one_mul, hAdjD]
  have hDiagonal : diagonalCompression V g = Matrix.diagonal (fun j ↦ (hG.eigenvalues j : ℂ)) := by
    change diagonalCompression (U * D) g = Matrix.diagonal (RCLike.ofReal ∘ hG.eigenvalues)
    rw [diagonalCompression_right_mul]
    simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, D] using
      hG.conjStarAlgAut_star_eigenvectorUnitary
  have hTrace : (diagonalCompression V h).trace = (diagonalCompression U h).trace := by
    change (diagonalCompression (U * D) h).trace = _
    rw [diagonalCompression_right_mul, Matrix.trace_mul_cycle, hDAdj, one_mul]
  have hEigen (j : k) : hG.eigenvalues j = ∑ i, ‖V i j‖ ^ 2 * Real.exp (t * h i) := by
    have hRow := re_diagonalCompression_apply V g j
    rw [hDiagonal, Matrix.diagonal_apply_eq, Complex.ofReal_re] at hRow
    exact hRow
  have hJensen (j : k) :
      Real.exp (t * (diagonalCompression V h j j).re) ≤ hG.eigenvalues j := by
    rw [re_diagonalCompression_apply, hEigen, Finset.mul_sum]
    have hConv := convexOn_exp.map_sum_le (t := Finset.univ)
      (w := fun i : n ↦ ‖V i j‖ ^ 2) (p := fun i ↦ t * h i)
      (fun _ _ ↦ sq_nonneg _) (sum_col_norm_sq_eq_one V hV j) (fun _ _ ↦ Set.mem_univ _)
    have hWeights : (∑ i, t * (‖V i j‖ ^ 2 * h i)) = ∑ i, ‖V i j‖ ^ 2 * (t * h i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hWeights]
    simpa only [smul_eq_mul] using hConv
  have hDet : G.det.re = ∏ j, hG.eigenvalues j := by
    rw [hG.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod (K := ℂ)]
    rfl
  have hProd := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun j _ ↦ (Real.exp_pos (t * (diagonalCompression V h j j).re)).le)
    (fun j _ ↦ hJensen j)
  have hSum : (∑ j, t * (diagonalCompression V h j j).re) =
      t * (diagonalCompression U h).trace.re := by
    rw [← Finset.mul_sum, ← Complex.re_sum]
    change t * (diagonalCompression V h).trace.re = _
    rw [hTrace]
  rw [← Real.exp_sum, hSum, ← hDet] at hProd
  exact hProd

/-- The logarithm of the compressed determinant is bounded below by
the linear term given by the compressed trace. -/
theorem trace_le_log_det_diagonalCompression_exp (U : Matrix n k ℂ)
    (hU : Uᴴ * U = 1) (h : n → ℝ) (t : ℝ) :
    t * (diagonalCompression U h).trace.re ≤
      Real.log (diagonalCompression U (fun i ↦ Real.exp (t * h i))).det.re := by
  have hExp := exp_trace_le_det_diagonalCompression_exp U hU h t
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hExp)).mpr hExp

end QtSelection.LR.Horn
