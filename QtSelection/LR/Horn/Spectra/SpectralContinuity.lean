import Mathlib.Analysis.CStarAlgebra.Matrix
import QtSelection.LR.Horn.Spectra.Weyl

/-!
# Stability of ordered Hermitian spectra

Weyl's inequalities bound the change of each ordered eigenvalue by the
operator norm of the matrix perturbation.
-/

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator

namespace QtSelection.LR.Horn

variable {n : ℕ}

/-- The absolute value of each ordered Hermitian eigenvalue is at most the
operator norm. -/
theorem abs_sortedSpectrum_le_opNorm {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (i : Fin n) :
    |sortedSpectrum hA i| ≤ ‖A‖ := by
  let x := sortedEigenbasis hA i
  have h := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A).le_opNorm x
  change ‖A.toEuclideanLin x‖ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A‖ * ‖x‖ at h
  have hx : ‖x‖ = 1 := (sortedEigenbasis hA).orthonormal.1 i
  rw [show A.toEuclideanLin x = (sortedSpectrum hA i : ℂ) • x from
    toEuclideanLin_sortedEigenbasis hA i] at h
  simpa only [norm_smul, hx, mul_one, Complex.norm_real, Real.norm_eq_abs,
    ← Matrix.cstar_norm_def] using h

private theorem sortedSpectrum_sub_le_opNorm {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin n) :
    sortedSpectrum hA i - sortedSpectrum hB i ≤ ‖A - B‖ := by
  let _ : NeZero n := ⟨Nat.ne_of_gt i.pos⟩
  let D := A - B
  let hD := hA.sub hB
  have he : B + D = A := by simp [D]
  have h : HermitianSpectra (sortedSpectrum hB) (sortedSpectrum hD) (sortedSpectrum hA) :=
    ⟨B, D, hB, hD, rfl, rfl, sortedSpectrum_congr he _ _⟩
  have hw := hermitianSpectra_weyl_upper h i 0 i (by simp)
  have hn := (le_abs_self (sortedSpectrum hD 0)).trans (abs_sortedSpectrum_le_opNorm hD 0)
  change sortedSpectrum hD 0 ≤ ‖A - B‖ at hn
  linarith only [hw, hn]

/-- An ordered eigenvalue changes by at most the operator norm of the
difference of the two Hermitian matrices. -/
theorem abs_sortedSpectrum_sub_le_opNorm {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin n) :
    |sortedSpectrum hA i - sortedSpectrum hB i| ≤ ‖A - B‖ := by
  rw [abs_le]
  refine ⟨?_, sortedSpectrum_sub_le_opNorm hA hB i⟩
  have h := sortedSpectrum_sub_le_opNorm hB hA i
  rw [norm_sub_rev] at h
  linarith only [h]

/-- The decreasing eigenvalue list is 1-Lipschitz from Hermitian matrices
with the operator norm to real lists with the supremum norm. -/
theorem sortedSpectrum_lipschitz :
    LipschitzWith 1 (fun A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
      sortedSpectrum (show A.val.IsHermitian from A.property)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro A B
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  change ‖sortedSpectrum (show A.val.IsHermitian from A.property) -
      sortedSpectrum (show B.val.IsHermitian from B.property)‖ ≤ ‖A.val - B.val‖
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using
    abs_sortedSpectrum_sub_le_opNorm (show A.val.IsHermitian from A.property)
      (show B.val.IsHermitian from B.property) i

/-- The ordered spectrum depends continuously on a Hermitian matrix. -/
theorem continuous_sortedSpectrum :
    Continuous (fun A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
      sortedSpectrum (show A.val.IsHermitian from A.property)) :=
  (sortedSpectrum_lipschitz (n := n)).continuous

end QtSelection.LR.Horn
