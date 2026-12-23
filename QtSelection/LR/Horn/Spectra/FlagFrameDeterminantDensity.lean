import QtSelection.LR.Horn.Spectra.FlagThirdFrameSlice
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Polynomial frame identities on a determinant principal open

An equality of continuous frame functions can be checked where the
third frame is invertible.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n : ℕ}

private abbrev Frame (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ
private abbrev FramePoly (n : ℕ) := MvPolynomial (Fin 3 × Fin (n+1) × Fin (n+1)) ℂ

theorem continuous_flagFrameEval (P : FramePoly n) :
    Continuous (fun X : Fin 3 → Frame n ↦ flagFrameEval X P) :=
  (MvPolynomial.continuous_eval P).comp (continuous_pi fun z ↦ by
    rcases z with ⟨s,i,j⟩
    exact (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply s)))

/-- Equality on the invertible third frames extends by continuity. -/
theorem eq_of_every_invertible_third_frame {L R : (Fin 3 → Frame n) → ℂ}
    (hL : Continuous L) (hR : Continuous R)
    (hEq : ∀ X : Fin 3 → Frame n, (X 2).det ≠ 0 → L X = R X) (X : Fin 3 → Frame n) :
    L X = R X := by
  let index := Fin 3 × Fin (n+1) × Fin (n+1)
  let toFrames (x : index → ℂ) (s : Fin 3) : Frame n := Matrix.of fun i j ↦ x (s,i,j)
  let detPoly : FramePoly n := (Matrix.of fun i j : Fin (n+1) ↦ MvPolynomial.X (2,i,j)).det
  have hDet (x : index → ℂ) : MvPolynomial.eval x detPoly = (toFrames x 2).det := by
    rw [show detPoly = _ from rfl, RingHom.map_det]
    congr 1
    ext i j
    simp [toFrames]
  have hNonzero : detPoly ≠ 0 := by
    intro h0
    have h := hDet (fun (_,i,j) ↦ (1 : Frame n) i j)
    change MvPolynomial.eval _ detPoly = (1 : Frame n).det at h
    simp [h0] at h
  have hCont : Continuous toFrames :=
    continuous_pi fun s ↦ continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (s,i,j)
  have hAll : Set.univ ⊆ {x : index → ℂ | L (toFrames x) = R (toFrames x)} := by
    rw [← (dense_eval_ne_zero hNonzero).closure_eq]
    apply closure_minimal _ (isClosed_eq (hL.comp hCont) (hR.comp hCont))
    intro x hx
    change MvPolynomial.eval x detPoly ≠ 0 at hx
    exact hEq (toFrames x) (by simpa only [← hDet x] using hx)
  exact hAll (Set.mem_univ (fun (s,i,j) ↦ X s i j))

end QtSelection.LR.Horn
