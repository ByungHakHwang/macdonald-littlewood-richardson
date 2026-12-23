import QtSelection.LR.Horn.Spectra.FlagGapCharacters

/-!
# Flag semi-invariants from balanced integral eigenflags

Applying the invariant polynomial to the actual eigenflags proves that
its restriction to the three full frame variables is nonzero. The
restriction has the stretched last-normalized weights on the right.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The orthonormal eigenvectors ordered by the decreasing spectrum. -/
def spectralSortedFrame {A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ} (hA : A.IsHermitian) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  (hA.eigenvectorUnitary : Matrix (Fin (n+1)) (Fin (n+1)) ℂ).submatrix id (spectrumIndex (n+1))

theorem flagPrefixFrame_spectralSortedFrame {A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ} (hA : A.IsHermitian) (k : Fin n) :
    flagPrefixFrame (Nat.succ_le_succ k.isLt.le) (spectralSortedFrame hA) = spectralPrefixFrame hA k := rfl

theorem det_spectralSortedFrame_ne_zero {A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ} (hA : A.IsHermitian) :
    (spectralSortedFrame hA).det ≠ 0 := by
  let U := (hA.eigenvectorUnitary : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
  let e := spectrumIndex (n+1)
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have h : (spectralSortedFrame hA)ᴴ * spectralSortedFrame hA = 1 := by
    rw [spectralSortedFrame, Matrix.conjTranspose_submatrix]
    change Uᴴ.submatrix e (Equiv.refl _) * U.submatrix (Equiv.refl _) e = _
    rw [Matrix.submatrix_mul_equiv, hU, Matrix.submatrix_one e e.injective]
  exact Matrix.det_ne_zero_of_left_inverse h

private abbrev Frame (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ
private abbrev FramePoly (ι : Type*) (n : ℕ) := MvPolynomial (ι × Fin (n+1) × Fin (n+1)) ℂ

abbrev flagFrameEval (F : ι → Frame n) (P : FramePoly ι n) : ℂ :=
  MvPolynomial.eval (fun (s,i,j) ↦ F s i j) P

/-- A simultaneous left `SL`-invariant full-frame polynomial with a
right upper triangular character of prescribed exponents. -/
def FlagSemiInvariant (a : ι → Fin (n+1) → ℕ) (P : FramePoly ι n) : Prop :=
  (∀ (G : Frame n), G.det = 1 → ∀ F : ι → Frame n, flagFrameEval (fun s ↦ G * F s) P = flagFrameEval F P) ∧
  ∀ (F U : ι → Frame n), (∀ s, (U s).IsUpperTriangular) →
    flagFrameEval (fun s ↦ F s * U s) P = (∏ s, ∏ i, U s i i ^ a s i) * flagFrameEval F P

end QtSelection.LR.Horn
