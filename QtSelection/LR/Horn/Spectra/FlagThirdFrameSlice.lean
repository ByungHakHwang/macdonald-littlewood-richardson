import QtSelection.LR.Horn.Spectra.FlagDeterminantTwists
import QtSelection.LR.Horn.Spectra.PolynomialNonvanishing

/-!
# Slicing a flag semi-invariant at its third frame

The invertible left action moves the third frame to a fixed invertible
matrix while preserving a nonzero value. Upper triangular changes of
that fixed frame determine the resulting two-frame character.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n : ℕ}

private abbrev Frame (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ
private abbrev FramePoly (ι : Type*) (n : ℕ) := MvPolynomial (ι × Fin (n+1) × Fin (n+1)) ℂ

/-- Add the fixed third frame to a pair of frames. -/
def appendThirdFlagFrame (X : Fin 2 → Frame n) (J : Frame n) : Fin 3 → Frame n := Fin.lastCases J X

@[simp] theorem appendThirdFlagFrame_last (X : Fin 2 → Frame n) (J : Frame n) : appendThirdFlagFrame X J 2 = J := by
  change Fin.lastCases J X (Fin.last 2) = J
  exact Fin.lastCases_last

@[simp] theorem appendThirdFlagFrame_castSucc (X : Fin 2 → Frame n) (J : Frame n) (k : Fin 2) :
    appendThirdFlagFrame X J k.castSucc = X k := by
  simp [appendThirdFlagFrame]

/-- Substitute constants for all entries of the third frame. -/
def flagThirdFrameSlice (J : Frame n) (P : FramePoly (Fin 3) n) : FramePoly (Fin 2) n :=
  MvPolynomial.aeval (fun (s,i,j) ↦ Fin.lastCases (MvPolynomial.C (J i j))
    (fun k : Fin 2 ↦ MvPolynomial.X (k,i,j)) s) P

theorem flagFrameEval_flagThirdFrameSlice (J : Frame n) (P : FramePoly (Fin 3) n) (X : Fin 2 → Frame n) :
    flagFrameEval X (flagThirdFrameSlice J P) = flagFrameEval (appendThirdFlagFrame X J) P := by
  change MvPolynomial.aeval _ (MvPolynomial.aeval _ P) = MvPolynomial.aeval _ P
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun W ↦ MvPolynomial.aeval W P)
  funext z
  rcases z with ⟨s,i,j⟩
  refine Fin.lastCases ?_ (fun k ↦ ?_) s
  · change MvPolynomial.eval _ (Fin.lastCases (MvPolynomial.C (J i j))
      (fun k : Fin 2 ↦ MvPolynomial.X (k,i,j)) (Fin.last 2)) = appendThirdFlagFrame X J 2 i j
    simp only [Fin.lastCases_last, MvPolynomial.eval_C, appendThirdFlagFrame_last]
  · simp [appendThirdFlagFrame]

/-- A nonzero frame polynomial has a nonzero value on invertible frames. -/
theorem exists_invertible_flagFrames_eval_ne_zero {ι : Type*} [Fintype ι] (P : FramePoly ι n) (hP : P ≠ 0) :
    ∃ X : ι → Frame n, (∀ s, (X s).det ≠ 0) ∧ flagFrameEval X P ≠ 0 := by
  let M (s : ι) : Matrix (Fin (n+1)) (Fin (n+1)) (FramePoly ι n) := Matrix.of fun i j ↦ MvPolynomial.X (s,i,j)
  have hEv (X : ι → Frame n) (s : ι) : flagFrameEval X (M s).det = (X s).det := by
    change MvPolynomial.eval _ (M s).det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [M]
  have hNonzero (s : ι) : (M s).det ≠ 0 := by
    intro h
    have h' := hEv (fun _ ↦ 1) s
    simp [h] at h'
  obtain ⟨x,hx⟩ := (dense_eval_ne_zero (mul_ne_zero hP (Finset.prod_ne_zero_iff.mpr fun s _ ↦ hNonzero s))).nonempty
  let X (s : ι) : Frame n := Matrix.of fun i j ↦ x (s,i,j)
  change flagFrameEval X (P * ∏ s, (M s).det) ≠ 0 at hx
  change MvPolynomial.eval (fun (s,i,j) ↦ X s i j) (P * ∏ s, (M s).det) ≠ 0 at hx
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hx
  exact ⟨X,fun s ↦ (hEv X s) ▸ hx.2 s (Finset.mem_univ s),hx.1⟩

/-- Slicing at an invertible third frame preserves a nonzero flag
polynomial with a determinant left character. -/
theorem flagThirdFrameSlice_ne_zero {a : Fin 3 → Fin (n+1) → ℕ} {P : FramePoly (Fin 3) n}
    (hP : P ≠ 0) (hInv : FlagSemiInvariant a P) {e : ℕ} (he : (∑ s, ∑ j, a s j) = (n+1)*e)
    (J : Frame n) (hJ : J.det ≠ 0) : flagThirdFrameSlice J P ≠ 0 := by
  obtain ⟨V,hV,hNonzero⟩ := exists_invertible_flagFrames_eval_ne_zero P hP
  let G := J * (V 2)⁻¹
  have hDetG : G.det ≠ 0 := by
    rw [show G = J * (V 2)⁻¹ from rfl, Matrix.det_mul]
    exact mul_ne_zero hJ (Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr (hV 2))).ne_zero
  have hThird : G * V 2 = J := by
    rw [show G = J * (V 2)⁻¹ from rfl, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hV 2)), Matrix.mul_one]
  let X (k : Fin 2) := G * V k.castSucc
  have hAppend : appendThirdFlagFrame X J = fun s ↦ G * V s := by
    funext s
    refine Fin.lastCases ?_ (fun k ↦ ?_) s
    · exact hThird.symm
    · simp [X]
  have hSlice : flagFrameEval X (flagThirdFrameSlice J P) ≠ 0 := by
    rw [flagFrameEval_flagThirdFrameSlice, hAppend, hInv.left_mul_of_det_ne_zero he G hDetG V]
    exact mul_ne_zero (pow_ne_zero _ hDetG) hNonzero
  intro h
  change MvPolynomial.eval _ (flagThirdFrameSlice J P) ≠ 0 at hSlice
  rw [h,map_zero] at hSlice
  exact hSlice rfl

/-- Row changes on the first two frames are computed by compensating
the fixed third frame with its upper triangular character. -/
theorem flagThirdFrameSlice_covariance {a : Fin 3 → Fin (n+1) → ℕ} {P : FramePoly (Fin 3) n}
    (hInv : FlagSemiInvariant a P) {e : ℕ} (he : (∑ s, ∑ j, a s j) = (n+1)*e)
    (X : Fin 2 → Frame n) (J G U : Frame n) (hG : G.det ≠ 0) (hU : U.IsUpperTriangular)
    (hEq : G*J = J*U) :
    (∏ j, U j j ^ a 2 j) * flagFrameEval (fun s ↦ G * X s) (flagThirdFrameSlice J P) =
      G.det^e * flagFrameEval X (flagThirdFrameSlice J P) := by
  rw [flagFrameEval_flagThirdFrameSlice, flagFrameEval_flagThirdFrameSlice]
  let V := appendThirdFlagFrame X J
  let V' := appendThirdFlagFrame (fun s ↦ G * X s) J
  let Q := appendThirdFlagFrame (fun _ ↦ (1 : Frame n)) U
  have hQ : ∀ s, (Q s).IsUpperTriangular := by
    intro s
    refine Fin.lastCases hU (fun k ↦ ?_) s
    rw [show Q k.castSucc = 1 by simp [Q]]
    intro i j hij
    exact Matrix.one_apply_ne (ne_of_gt hij)
  have hChange : (fun s ↦ G * V s) = fun s ↦ V' s * Q s := by
    funext s
    refine Fin.lastCases hEq (fun k ↦ ?_) s
    simp [V,V',Q]
  have hChar : (∏ s, ∏ j, Q s j j ^ a s j) = ∏ j, U j j ^ a 2 j := by
    rw [Fin.prod_univ_castSucc]
    simp [Q, show (Fin.last 2 : Fin 3) = 2 from rfl]
  have hL := hInv.left_mul_of_det_ne_zero he G hG V
  rw [hChange, hInv.2 V' Q hQ, hChar] at hL
  exact hL

end QtSelection.LR.Horn
