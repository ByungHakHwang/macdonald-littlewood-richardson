import QtSelection.LR.Horn.Spectra.SpectralFlagNormMinimum

/-!
# Determinant and Gram matrix of a Hermitian exponential

Diagonalization computes the determinant of a Hermitian exponential and
shows that a half exponential is a determinant-one Gram factor in every
traceless Hermitian direction.
-/

noncomputable section

open Matrix NormedSpace
open scoped Matrix

namespace QtSelection.LR.Horn

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The determinant of a Hermitian exponential is the exponential of its real trace. -/
theorem det_exp_eq_ofReal_exp_trace_of_isHermitian {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    (exp H).det = (Real.exp H.trace.re : ℂ) := by
  let u := hH.eigenvectorUnitary
  let D : Matrix m m ℂ := u
  let Q := Unitary.toUnits u
  let E : Matrix m m ℂ := Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ))
  have hSpec : H = D * E * Dᴴ := by
    change H = D * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Dᴴ
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, D, u] using
      hH.spectral_theorem
  have hExp : exp H = D *
      Matrix.diagonal (fun i ↦ (Real.exp (hH.eigenvalues i) : ℂ)) * Dᴴ := by
    calc
      exp H = exp ((Q : Matrix m m ℂ) * E * (↑Q⁻¹ : Matrix m m ℂ)) := congrArg exp hSpec
      _ = _ := by
        rw [Matrix.exp_units_conj]
        have hDiag : exp E = Matrix.diagonal (fun i ↦ (Real.exp (hH.eigenvalues i) : ℂ)) := by
          unfold E
          rw [Matrix.exp_diagonal, Pi.exp_def]
          simp only [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]
        rw [hDiag]
        rfl
  have hDAdj : D * Dᴴ = 1 := Unitary.coe_mul_star_self u
  have hTrace : H.trace.re = ∑ i, hH.eigenvalues i := by
    rw [hH.trace_eq_sum_eigenvalues, Complex.re_sum]
    rfl
  rw [hExp]
  calc
    _ = (Matrix.diagonal fun i ↦ (Real.exp (hH.eigenvalues i) : ℂ)).det * (D.det * Dᴴ.det) := by
      rw [Matrix.det_mul, Matrix.det_mul]
      ring
    _ = _ := by
      have hProd : (↑(∏ i, Real.exp (hH.eigenvalues i)) : ℂ) =
          ∏ i, (Real.exp (hH.eigenvalues i) : ℂ) := map_prod Complex.ofRealHom _ _
      rw [← Matrix.det_mul, hDAdj, Matrix.det_one, mul_one, Matrix.det_diagonal,
        ← hProd, ← Real.exp_sum, hTrace]

/-- A traceless Hermitian direction admits a determinant-one exponential
whose Gram matrix is the exponential of the original direction. -/
theorem exists_det_one_conjTranspose_mul_eq_exp_smul {H : Matrix m m ℂ}
    (hH : H.IsHermitian) (hTrace : H.trace = 0) (t : ℝ) :
    ∃ G : Matrix m m ℂ, G.det = 1 ∧ Gᴴ * G = exp (t • H) := by
  let K := (t / 2) • H
  have hK : K.IsHermitian := hH.smul (isSelfAdjoint_iff.mpr (star_trivial (t / 2)))
  have hTrK : K.trace = 0 := by
    change ((t / 2) • H).trace = 0
    rw [Matrix.trace_smul, hTrace, smul_zero]
  refine ⟨exp K, ?_, ?_⟩
  · rw [det_exp_eq_ofReal_exp_trace_of_isHermitian hK, hTrK, Complex.zero_re, Real.exp_zero,
      Complex.ofReal_one]
  · rw [hK.exp.eq, ← Matrix.exp_add_of_commute _ _ (Commute.refl K)]
    change exp ((t / 2) • H + (t / 2) • H) = _
    rw [← add_smul, add_halves]

end QtSelection.LR.Horn
