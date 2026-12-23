import QtSelection.LR.Horn.Spectra.FlagThirdFrameSlice
import QtSelection.LR.Horn.Spectra.SpectralBoundaryFlagSemiInvariant
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The output weight on a two-frame slice

Slicing at the reversal permutation changes a lower unitriangular
left action into an upper unitriangular change of the third frame.
The diagonal action on the slice has the stretched output weight.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n : ℕ}

private abbrev Frame (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ

abbrev reversalFlagFrame (n : ℕ) : Frame n := (Fin.revPerm : Equiv.Perm (Fin (n+1))).permMatrix ℂ

theorem reversalFrame_det_ne_zero (n : ℕ) : (reversalFlagFrame n).det ≠ 0 := by
  have hPerm : (Fin.revPerm : Equiv.Perm (Fin (n+1))) * Fin.revPerm = 1 := Equiv.ext Fin.rev_rev
  have hInv : reversalFlagFrame n * reversalFlagFrame n = 1 := by rw [← Matrix.permMatrix_mul, hPerm, Matrix.permMatrix_one]
  exact Matrix.det_ne_zero_of_right_inverse hInv

private theorem mul_reversalFrame_eq (G : Frame n) : G * reversalFlagFrame n = reversalFlagFrame n * (G.submatrix Fin.rev Fin.rev) := by
  ext i j
  change ((fun k ↦ G i k) ᵥ* reversalFlagFrame n) j = (reversalFlagFrame n *ᵥ fun k ↦ G k.rev j.rev) i
  rw [Matrix.vecMul_permMatrix, Matrix.permMatrix_mulVec]
  simp

private theorem reverseLower_isUpper {G : Frame n} (hG : G.IsLowerTriangular) :
    (G.submatrix Fin.rev Fin.rev).IsUpperTriangular := by
  intro i j hij
  exact hG (show i.rev < j.rev from Fin.rev_lt_rev.mpr hij)

theorem slice_eq_of_lowerUnitriangular {a : Fin 3 → Fin (n+1) → ℕ}
    {P : MvPolynomial (Fin 3 × Fin (n+1) × Fin (n+1)) ℂ} (hInv : FlagSemiInvariant a P)
    {e : ℕ} (he : (∑ s, ∑ j, a s j) = (n+1)*e)
    (G : Frame n) (hG : G.IsLowerTriangular) (hD : ∀ i, G i i = 1) (X : Fin 2 → Frame n) :
    flagFrameEval (fun s ↦ G*X s) (flagThirdFrameSlice (reversalFlagFrame n) P) = flagFrameEval X (flagThirdFrameSlice (reversalFlagFrame n) P) := by
  have hDet : G.det = 1 := by rw [Matrix.det_of_isLowerTriangular G hG]; simp only [hD, Finset.prod_const_one]
  have h := flagThirdFrameSlice_covariance hInv he X (reversalFlagFrame n) G (G.submatrix Fin.rev Fin.rev)
    (by rw [hDet]; exact one_ne_zero) (reverseLower_isUpper hG) (mul_reversalFrame_eq G)
  simpa only [Matrix.submatrix_apply, hD, hDet, one_pow, Finset.prod_const_one, one_mul] using h

theorem slice_diagonal_spectralBoundary {D E F : YoungDiagram} {d : ℕ}
    {P : MvPolynomial (Fin 3 × Fin (n+1) × Fin (n+1)) ℂ}
    (hInv : FlagSemiInvariant (fun s i ↦ d * spectralBoundaryFlagWeight D E F s i) P)
    (he : (∑ s : Fin 3, ∑ i : Fin (n+1), d * spectralBoundaryFlagWeight D E F s i) = (n+1)*(d * F.rowLen 0))
    (x : Fin (n+1) → ℂ) (hx : ∀ i, x i ≠ 0) (X : Fin 2 → Frame n) :
    flagFrameEval (fun s ↦ Matrix.diagonal x * X s) (flagThirdFrameSlice (reversalFlagFrame n) P) =
      (∏ i, x i ^ (d * F.rowLen i.val)) * flagFrameEval X (flagThirdFrameSlice (reversalFlagFrame n) P) := by
  let G := Matrix.diagonal x
  let U := G.submatrix Fin.rev Fin.rev
  have hG : G.det ≠ 0 := by rw [show G.det = _ from Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx i
  have hg : G.IsLowerTriangular := by
    intro i j hij
    exact Matrix.diagonal_apply_ne _ (ne_of_lt hij)
  have hH := flagThirdFrameSlice_covariance hInv he X (reversalFlagFrame n) G U hG (reverseLower_isUpper hg) (mul_reversalFrame_eq G)
  have hDiag (i : Fin (n+1)) : U i i = x i.rev := Matrix.diagonal_apply_eq _ _
  have hReorder : (∏ i : Fin (n+1), x i ^ (d * F.rowLen i.val)) =
      ∏ i : Fin (n+1), x i.rev ^ (d * F.rowLen i.rev.val) :=
    (Fintype.prod_equiv Fin.revPerm _ _ (fun _ ↦ rfl)).symm
  have hProduct : (∏ j, U j j ^ (d * spectralBoundaryFlagWeight D E F 2 j)) *
      (∏ i : Fin (n+1), x i ^ (d * F.rowLen i.val)) = G.det^(d * F.rowLen 0) := by
    rw [hReorder, ← Finset.prod_mul_distrib, show G.det = _ from Matrix.det_diagonal, ← Finset.prod_pow]
    calc
      _ = ∏ i : Fin (n+1), x i.rev ^ (d * F.rowLen 0) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [hDiag, ← pow_add]
        change x i.rev ^ (d * (F.rowLen 0 - F.rowLen i.rev.val) + d * F.rowLen i.rev.val) = _
        rw [← Nat.mul_add, Nat.sub_add_cancel (F.rowLen_anti 0 _ (Nat.zero_le _))]
      _ = _ := Fintype.prod_equiv Fin.revPerm _ _ (fun _ ↦ rfl)
  have hChar : (∏ j, U j j ^ (d * spectralBoundaryFlagWeight D E F 2 j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (by rw [hDiag]; exact hx i.rev)
  apply mul_left_cancel₀ hChar
  rw [hH, ← mul_assoc, hProduct]

end QtSelection.LR.Horn
