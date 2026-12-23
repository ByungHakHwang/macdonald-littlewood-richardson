import QtSelection.LR.Horn.Spectra.SpectralEigenflagMoment

/-!
# Global minimum for balanced eigenflags

The Gram matrix of a determinant-one change of coordinates is the
exponential of a traceless Hermitian matrix. The minimum along Hermitian
directions therefore gives a minimum over all determinant-one matrices.
-/

noncomputable section

open Matrix
open scoped Matrix ComplexOrder

namespace QtSelection.LR.Horn

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- A positive definite Hermitian matrix with determinant one is the
exponential of a traceless Hermitian matrix. -/
theorem exists_exp_traceless_hermitian_of_posDef_det_one {P : Matrix m m ℂ}
    (hP : P.PosDef) (hd : P.det = 1) :
    ∃ H : Matrix m m ℂ, H.IsHermitian ∧ H.trace = 0 ∧ NormedSpace.exp H = P := by
  let u := hP.isHermitian.eigenvectorUnitary
  let D : Matrix m m ℂ := u
  let L : Matrix m m ℂ := Matrix.diagonal (fun i ↦ (Real.log (hP.isHermitian.eigenvalues i) : ℂ))
  let H := D * L * Dᴴ
  have hL : L.IsHermitian := Matrix.isHermitian_diagonal_iff.mpr fun i ↦ Complex.conj_ofReal _
  refine ⟨H, Matrix.isHermitian_mul_mul_conjTranspose D hL, ?_, ?_⟩
  · have hDet : P.det.re = ∏ i, hP.isHermitian.eigenvalues i := by
      rw [hP.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod (K := ℂ)]
      rfl
    have hLog : (∑ i, Real.log (hP.isHermitian.eigenvalues i)) = 0 := by
      rw [← Real.log_prod (fun i _ ↦ (hP.eigenvalues_pos i).ne'), ← hDet, hd, Complex.one_re, Real.log_one]
    have hAdjD : Dᴴ * D = 1 := Unitary.coe_star_mul_self u
    change (D * L * Dᴴ).trace = _
    rw [Matrix.trace_mul_cycle, hAdjD, one_mul]
    change (Matrix.diagonal (fun i ↦ (Real.log (hP.isHermitian.eigenvalues i) : ℂ))).trace = 0
    rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, hLog, Complex.ofReal_zero]
  · let Q := Unitary.toUnits u
    change NormedSpace.exp ((Q : Matrix m m ℂ) * L * (↑Q⁻¹ : Matrix m m ℂ)) = P
    rw [Matrix.exp_units_conj]
    have hExp : NormedSpace.exp L =
        Matrix.diagonal (fun i ↦ (hP.isHermitian.eigenvalues i : ℂ)) := by
      unfold L
      rw [Matrix.exp_diagonal, Pi.exp_def]
      simp_rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Real.exp_log (hP.eigenvalues_pos _)]
    rw [hExp]
    change D * Matrix.diagonal (RCLike.ofReal ∘ hP.isHermitian.eigenvalues) * Dᴴ = P
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, D, u] using
      hP.isHermitian.spectral_theorem.symm

/-- The Gram matrix of a determinant-one matrix admits a traceless Hermitian logarithm. -/
theorem exists_exp_eq_conjTranspose_mul_of_det_one (G : Matrix m m ℂ) (hG : G.det = 1) :
    ∃ H : Matrix m m ℂ, H.IsHermitian ∧ H.trace = 0 ∧ NormedSpace.exp H = Gᴴ * G := by
  have hUnit : IsUnit G := Matrix.isUnit_iff_isUnit_det G |>.mpr (hG ▸ isUnit_one)
  apply exists_exp_traceless_hermitian_of_posDef_det_one
    (Matrix.PosDef.conjTranspose_mul_self G (Matrix.mulVec_injective_of_isUnit hUnit))
  rw [Matrix.det_mul, Matrix.det_conjTranspose, hG, star_one, one_mul]

/-- The log Gram determinant of balanced Hermitian eigenflags is
nonnegative after any determinant-one change of coordinates. -/
theorem spectralEigenflag_log_gram_det_nonneg {n : ℕ} {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hM : ∀ s, (M s).IsHermitian)
    (hZero : ∑ s, M s = 0) (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hG : G.det = 1) :
    0 ≤ ∑ p : ι × Fin n, spectralGapWeight (hM p.1) p.2 *
      Real.log ((G * spectralPrefixFrame (hM p.1) p.2)ᴴ *
        (G * spectralPrefixFrame (hM p.1) p.2)).det.re := by
  obtain ⟨H, hH, hTr, hExp⟩ := exists_exp_eq_conjTranspose_mul_of_det_one G hG
  have hMin := spectralEigenflag_weightedFrameLogDet_minimum M hM hZero hH hTr 1
  rw [weightedFrameLogDet_zero _ (fun p ↦ spectralPrefixFrame_conjTranspose_mul (hM p.1) p.2)] at hMin
  simpa only [weightedFrameLogDet, one_smul, hExp, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hMin

end QtSelection.LR.Horn
