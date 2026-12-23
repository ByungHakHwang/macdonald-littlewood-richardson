import QtSelection.LR.Horn.Spectra.PluckerTensorOrbitMinimum
import QtSelection.LR.Horn.Spectra.SpectralFlagMomentConverse
import QtSelection.LR.Horn.Spectra.HermitianExponentialDeterminant

/-!
# A Plücker norm minimum forces the frame moment equation

For orthonormal frames the Plücker norm along a determinant-one
positive exponential is the product of the compressed Gram
determinants. Stationarity of its logarithm yields the scalar sum of
weighted orthogonal projections.
-/

noncomputable section

open Matrix NormedSpace
open scoped Matrix Topology ComplexOrder

namespace QtSelection.LR.Horn

private theorem det_re_pos_of_gram_mulVec_injective {n k : Type*}
    [Fintype n] [Fintype k] [DecidableEq k] (B : Matrix n k ℂ)
    (hB : Function.Injective B.mulVec) : 0 < (Bᴴ * B).det.re := by
  have hp := Matrix.PosDef.conjTranspose_mul_self B hB
  have he : (Bᴴ * B).det.re = ∏ i, hp.isHermitian.eigenvalues i := by
    rw [hp.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod (K := ℂ)]
    rfl
  rw [he]
  exact Finset.prod_pos fun i _ ↦ hp.eigenvalues_pos i

/-- A nonzero scalar multiple of the tensor of orthonormal frames has
minimal norm along the determinant-one action only when its weighted
projection sum is scalar. -/
theorem exists_scalar_projectionSum_of_pluckerTensor_minimum {n : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (r N : ι → ℕ)
    (U : ∀ s, Matrix (Fin n) (Fin (r s)) ℂ) (hU : ∀ s, (U s)ᴴ * U s = 1)
    (c : ℂ) (hc : c ≠ 0)
    (hMin : ∀ (G : Matrix (Fin n) (Fin n) ℂ), G.det = 1 →
      (∑ x, ‖(c • pluckerTensorCoordinate U N) x‖ ^ 2) ≤
        ∑ x, ‖(pluckerTensorMatrix r N G *ᵥ (c • pluckerTensorCoordinate U N)) x‖ ^ 2) :
    ∃ d : ℝ, (∑ s, (↑(N s : ℝ) : ℂ) • (U s * (U s)ᴴ)) =
      (d : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hScale (w : PluckerTensorIndex (Fin n) r N → ℂ) :
      (∑ x, ‖(c • w) x‖ ^ 2) = ‖c‖ ^ 2 * ∑ x, ‖w x‖ ^ 2 := by
    simp only [Pi.smul_apply, norm_smul, mul_pow, Finset.mul_sum]
  have hMin' (G : Matrix (Fin n) (Fin n) ℂ) (hG : G.det = 1) :
      (∑ x, ‖pluckerTensorCoordinate U N x‖ ^ 2) ≤
        ∑ x, ‖pluckerTensorCoordinate (fun s ↦ G * U s) N x‖ ^ 2 := by
    have h := hMin G hG
    rw [Matrix.mulVec_smul, hScale, hScale, pluckerTensorMatrix_mulVec] at h
    exact le_of_mul_le_mul_left h (pow_pos (norm_pos_iff.mpr hc) _)
  have hBase : (∑ x, ‖pluckerTensorCoordinate U N x‖ ^ 2) = 1 := by
    rw [sum_sq_pluckerTensorCoordinate]
    simp [hU]
  apply exists_scalar_projectionSum_of_weightedFrameLogDet_localMin U hU (fun s ↦ (N s : ℝ))
  intro H hH hTrace
  apply Filter.Eventually.of_forall
  intro t
  obtain ⟨G, hG, hGram⟩ := exists_det_one_conjTranspose_mul_eq_exp_smul hH hTrace t
  let D (s : ι) := ((G * U s)ᴴ * (G * U s)).det.re
  have hD (s : ι) : (G * U s)ᴴ * (G * U s) = (U s)ᴴ * exp (t • H) * U s := by
    rw [← hGram, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hDPos (s : ι) : 0 < D s := by
    have hUInj : Function.Injective (U s).mulVec := by
      refine Function.LeftInverse.injective (g := (U s)ᴴ.mulVec) fun x ↦ ?_
      rw [Matrix.mulVec_mulVec, hU s, Matrix.one_mulVec]
    have hUnit : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).mpr (hG ▸ isUnit_one)
    apply det_re_pos_of_gram_mulVec_injective
    intro x y hxy
    simp only [← Matrix.mulVec_mulVec] at hxy
    exact hUInj (Matrix.mulVec_injective_of_isUnit hUnit hxy)
  have hProd := hMin' G hG
  rw [hBase, sum_sq_pluckerTensorCoordinate] at hProd
  have hLog : 0 ≤ Real.log (∏ s, (D s) ^ N s) := Real.log_nonneg hProd
  rw [Real.log_prod (fun s _ ↦ (pow_pos (hDPos s) _).ne')] at hLog
  rw [weightedFrameLogDet_zero U hU]
  simpa only [Real.log_pow, D, hD, weightedFrameLogDet] using hLog

end QtSelection.LR.Horn
