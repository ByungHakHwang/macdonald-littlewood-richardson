import QtSelection.LR.Horn.Spectra.SpectralFlagSemiInvariant

/-!
# Determinant twists of flag semi-invariants

Multiplying by full frame determinants adds a constant to each list
of right weights. The total weight also determines the simultaneous
left action of an arbitrary invertible matrix.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {ι : Type*} [Fintype ι] {n : ℕ}

private abbrev Frame (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ
private abbrev FramePoly (ι : Type*) (n : ℕ) := MvPolynomial (ι × Fin (n+1) × Fin (n+1)) ℂ

/-- Multiply a flag polynomial by a power of the determinant of each
full frame. -/
def flagDeterminantTwist (b : ι → ℕ) (P : FramePoly ι n) : FramePoly ι n :=
  (∏ s, ((Matrix.of fun i j : Fin (n+1) ↦ (MvPolynomial.X (s,i,j) : FramePoly ι n)).det) ^ b s) * P

theorem flagFrameEval_flagDeterminantTwist (b : ι → ℕ) (P : FramePoly ι n) (F : ι → Frame n) :
    flagFrameEval F (flagDeterminantTwist b P) = (∏ s, (F s).det ^ b s) * flagFrameEval F P := by
  change MvPolynomial.eval _ _ = (∏ s, (F s).det ^ b s) * _
  rw [flagDeterminantTwist, map_mul, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro s _
  rw [map_pow, RingHom.map_det]
  congr 2
  ext i j
  simp

/-- Determinant twists restore the last weights while preserving the
nonzero value at every tuple of invertible frames. -/
theorem FlagSemiInvariant.determinantTwist {a : ι → Fin (n+1) → ℕ} {P : FramePoly ι n}
    (hP : FlagSemiInvariant a P) (b : ι → ℕ) :
    FlagSemiInvariant (fun s i ↦ a s i + b s) (flagDeterminantTwist b P) := by
  constructor
  · intro G hG F
    rw [flagFrameEval_flagDeterminantTwist, flagFrameEval_flagDeterminantTwist, hP.1 G hG F]
    simp only [Matrix.det_mul, hG, one_mul]
  · intro F U hU
    rw [flagFrameEval_flagDeterminantTwist, flagFrameEval_flagDeterminantTwist, hP.2 F U hU]
    simp only [Matrix.det_mul, mul_pow, Finset.prod_mul_distrib, Matrix.det_of_isUpperTriangular (hU _),
      pow_add, Finset.prod_pow]
    ring

theorem flagFrameEval_flagDeterminantTwist_ne_zero (b : ι → ℕ) (P : FramePoly ι n) (F : ι → Frame n)
    (hF : ∀ s, (F s).det ≠ 0) (hP : flagFrameEval F P ≠ 0) :
    flagFrameEval F (flagDeterminantTwist b P) ≠ 0 := by
  rw [flagFrameEval_flagDeterminantTwist]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun s _ ↦ pow_ne_zero _ (hF s)) hP

/-- The degree divided by the ambient dimension is the determinant
exponent of the simultaneous left invertible action. -/
theorem FlagSemiInvariant.left_mul_of_det_ne_zero {a : ι → Fin (n+1) → ℕ} {P : FramePoly ι n}
    (hP : FlagSemiInvariant a P) {e : ℕ} (he : (∑ s, ∑ j, a s j) = (n+1)*e)
    (G : Frame n) (hG : G.det ≠ 0) (F : ι → Frame n) :
    flagFrameEval (fun s ↦ G * F s) P = G.det ^ e * flagFrameEval F P := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq G.det (Nat.succ_pos n)
  have hc₀ : c ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.succ_ne_zero n)] at hc
    exact hG hc.symm
  let H : Frame n := c⁻¹ • G
  have hH : H.det = 1 := by
    simp only [H, Matrix.det_smul, Fintype.card_fin, inv_pow, hc, inv_mul_cancel₀ hG]
  let U : Frame n := Matrix.diagonal fun _ ↦ c
  have hU : U.IsUpperTriangular := by
    intro i j hij
    exact Matrix.diagonal_apply_ne _ (ne_of_gt hij)
  have hGU (s : ι) : G * F s = (H * F s) * U := by
    have hScalar : U = c • (1 : Frame n) := by
      ext i j
      by_cases hij : i = j <;> simp [U, hij]
    rw [hScalar, Matrix.mul_smul, Matrix.mul_one, show H = c⁻¹ • G from rfl,
      Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc₀, one_smul]
  rw [show (fun s ↦ G * F s) = (fun s ↦ (H * F s) * U) from funext hGU,
    hP.2 (fun s ↦ H * F s) (fun _ ↦ U) (fun _ ↦ hU), hP.1 H hH F]
  simp only [U, Matrix.diagonal_apply_eq, Finset.prod_pow_eq_pow_sum, he, pow_mul, hc]

end QtSelection.LR.Horn
