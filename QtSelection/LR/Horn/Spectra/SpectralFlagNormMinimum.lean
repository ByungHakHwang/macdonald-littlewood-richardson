import QtSelection.LR.Horn.Spectra.SpectralFlagNormJensen
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Balanced frame determinant minimum

The weighted sum of the logarithms of the Gram determinants of transformed
orthonormal frames is minimized at the identity in every traceless Hermitian
direction, whenever their weighted projections sum to a scalar matrix.
-/

noncomputable section

open Matrix
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-- Determinant Jensen for exponentiating an arbitrary Hermitian direction. -/
theorem trace_le_log_det_compression_exp (U : Matrix n k ℂ) (hU : Uᴴ * U = 1)
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    t * (Uᴴ * H * U).trace.re ≤ Real.log (Uᴴ * NormedSpace.exp (t • H) * U).det.re := by
  let D : Matrix n n ℂ := hH.eigenvectorUnitary
  let V := Dᴴ * U
  have hDAdj : D * Dᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hV : Vᴴ * V = 1 := by
    change (Dᴴ * U)ᴴ * (Dᴴ * U) = 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc D Dᴴ U, hDAdj, Matrix.one_mul, hU]
  have hSpec : H = D * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Dᴴ := by
    change H = D * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Dᴴ
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, D] using
      hH.spectral_theorem
  have hScaled : t • H = D * Matrix.diagonal (fun i ↦ (↑(t * hH.eigenvalues i) : ℂ)) * Dᴴ := by
    calc
      t • H = t • (D * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Dᴴ) :=
        congrArg (t • ·) hSpec
      _ = _ := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul D, ← Matrix.diagonal_smul]
        congr 1
        apply congrArg (D * ·)
        apply congrArg Matrix.diagonal
        funext i
        change t • (hH.eigenvalues i : ℂ) = (↑(t * hH.eigenvalues i) : ℂ)
        rw [Complex.real_smul, Complex.ofReal_mul]
  let Q := Unitary.toUnits hH.eigenvectorUnitary
  have hExp : NormedSpace.exp (t • H) =
      D * Matrix.diagonal (fun i ↦ (↑(Real.exp (t * hH.eigenvalues i)) : ℂ)) * Dᴴ := by
    rw [hScaled]
    change NormedSpace.exp
      ((Q : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ (↑(t * hH.eigenvalues i) : ℂ)) *
        (↑Q⁻¹ : Matrix n n ℂ)) = _
    rw [Matrix.exp_units_conj, Matrix.exp_diagonal]
    rw [Pi.exp_def]
    simp only [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]
    rfl
  have hCompress (d : n → ℝ) : diagonalCompression V d =
      Uᴴ * (D * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Dᴴ) * U := by
    simp only [diagonalCompression, V, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hTrace := congrArg (fun M : Matrix n n ℂ ↦ Uᴴ * M * U) hSpec
  change Uᴴ * H * U = Uᴴ * (D * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Dᴴ) * U at hTrace
  rw [hExp, hTrace, ← hCompress, ← hCompress]
  exact trace_le_log_det_diagonalCompression_exp V hV hH.eigenvalues t

variable {ι : Type*} [Fintype ι] {d : ι → Type*} [∀ s, Fintype (d s)] [∀ s, DecidableEq (d s)]

/-- A family of orthonormal frames determines one weighted log Gram
determinant along each Hermitian direction of deformation. -/
def weightedFrameLogDet (U : ∀ s, Matrix n (d s) ℂ) (a : ι → ℝ)
    (H : Matrix n n ℂ) (t : ℝ) : ℝ :=
  ∑ s, a s * Real.log ((U s)ᴴ * NormedSpace.exp (t • H) * U s).det.re

/-- The weighted logarithmic Gram determinant at the identity is zero. -/
theorem weightedFrameLogDet_zero (U : ∀ s, Matrix n (d s) ℂ)
    (hU : ∀ s, (U s)ᴴ * U s = 1) (a : ι → ℝ) (H : Matrix n n ℂ) :
    weightedFrameLogDet U a H 0 = 0 := by
  simp [weightedFrameLogDet, NormedSpace.exp_zero, hU]

/-- When the sum of the weighted frame projections is scalar, determinant
Jensen bounds the weighted objective by the ambient trace. -/
theorem trace_le_weightedFrameLogDet (U : ∀ s, Matrix n (d s) ℂ)
    (hU : ∀ s, (U s)ᴴ * U s = 1) (a : ι → ℝ) (ha : ∀ s, 0 ≤ a s)
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (t c : ℝ)
    (hMoment : (∑ s, (a s : ℂ) • (U s * (U s)ᴴ)) = (c : ℂ) • (1 : Matrix n n ℂ)) :
    t * (c * H.trace.re) ≤ weightedFrameLogDet U a H t := by
  have hTrace :
      (∑ s, a s * ((U s)ᴴ * H * U s).trace.re) = c * H.trace.re := by
    have hComplex :
        (∑ s, (a s : ℂ) • ((U s)ᴴ * H * U s).trace) = (c : ℂ) • H.trace := by
      calc
        (∑ s, (a s : ℂ) • ((U s)ᴴ * H * U s).trace) =
            (H * ∑ s, (a s : ℂ) • (U s * (U s)ᴴ)).trace := by
          rw [Matrix.mul_sum, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
        _ = _ := by rw [hMoment, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul]
    simpa only [Complex.re_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using congrArg Complex.re hComplex
  have hSum := Finset.sum_le_sum (s := Finset.univ) fun s _ ↦
    mul_le_mul_of_nonneg_left (trace_le_log_det_compression_exp (U s) (hU s) hH t) (ha s)
  calc
    t * (c * H.trace.re) = ∑ s, a s * (t * ((U s)ᴴ * H * U s).trace.re) := by
      rw [← hTrace, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ mul_left_comm _ _ _
    _ ≤ weightedFrameLogDet U a H t := hSum

/-- Balanced (weighted orthogonal projections with scalar sum) frames
minimize the weighted log Gram determinants in every traceless Hermitian direction. -/
theorem weightedFrameLogDet_minimum (U : ∀ s, Matrix n (d s) ℂ)
    (hU : ∀ s, (U s)ᴴ * U s = 1) (a : ι → ℝ) (ha : ∀ s, 0 ≤ a s)
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (hTr : H.trace = 0) (t c : ℝ)
    (hMoment : (∑ s, (a s : ℂ) • (U s * (U s)ᴴ)) = (c : ℂ) • (1 : Matrix n n ℂ)) :
    weightedFrameLogDet U a H 0 ≤ weightedFrameLogDet U a H t := by
  rw [weightedFrameLogDet_zero U hU a H]
  simpa only [hTr, Complex.zero_re, mul_zero] using
    trace_le_weightedFrameLogDet U hU a ha hH t c hMoment

end QtSelection.LR.Horn
