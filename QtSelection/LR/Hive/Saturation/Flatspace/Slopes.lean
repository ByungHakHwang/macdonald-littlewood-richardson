import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import QtSelection.LR.Hive.Measure

/-!
# Global directional slope inequalities for hives

Each unit rhombus compares two parallel edges. Iterating the adjacent
comparisons gives the three orders on directional slopes used to
construct supporting planes for the unit triangles of a hive.
-/

open QtSelection.LR.Hive.Measure (valueAt)

namespace QtSelection.LR.Hive.Saturation

variable {n : ℕ} {f : Vertex n → ℝ}

/-- The label difference along the edge in direction `(0,1)`. -/
def verticalSlope (f : Vertex n → ℝ) (j i : ℕ) : ℝ :=
  valueAt f j (i + 1) - valueAt f j i

/-- The label difference along the edge in direction `(1,0)`. -/
def horizontalSlope (f : Vertex n → ℝ) (j i : ℕ) : ℝ :=
  valueAt f (j + 1) i - valueAt f j i

/-- The label difference along the edge in direction `(1,1)`. -/
def diagonalSlope (f : Vertex n → ℝ) (j i : ℕ) : ℝ :=
  valueAt f (j + 1) (i + 1) - valueAt f j i

private theorem diagonalRhombus_steps (hf : RhombusConcave f) {j i : ℕ}
    (hji : j < i) (hin : i < n) :
    verticalSlope f j i ≤ verticalSlope f (j + 1) i ∧
      horizontalSlope f j i ≤ horizontalSlope f j (i + 1) := by
  have h : valueAt f (j + 1) i + valueAt f j (i + 1) ≤
      valueAt f j i + valueAt f (j + 1) (i + 1) := by
    simpa (disch := omega) only [valueAt, dite_eq_left] using hf.1 j i hji hin
  constructor <;> dsimp only [verticalSlope, horizontalSlope] <;> linarith only [h]

private theorem verticalRhombus_steps (hf : RhombusConcave f) {j i : ℕ}
    (hji : j < i) (hin : i < n) :
    horizontalSlope f (j + 1) (i + 1) ≤ horizontalSlope f j i ∧
      diagonalSlope f (j + 1) i ≤ diagonalSlope f j i := by
  have h : valueAt f j i + valueAt f (j + 2) (i + 1) ≤
      valueAt f (j + 1) i + valueAt f (j + 1) (i + 1) := by
    simpa (disch := omega) only [valueAt, dite_eq_left] using hf.2.1 j i hji hin
  constructor <;> dsimp only [horizontalSlope, diagonalSlope] <;> linarith only [h]

private theorem horizontalRhombus_steps (hf : RhombusConcave f) {j i : ℕ}
    (hji : j ≤ i) (hin : i + 2 ≤ n) :
    verticalSlope f (j + 1) (i + 1) ≤ verticalSlope f j i ∧
      diagonalSlope f j (i + 1) ≤ diagonalSlope f j i := by
  have h : valueAt f j i + valueAt f (j + 1) (i + 2) ≤
      valueAt f j (i + 1) + valueAt f (j + 1) (i + 1) := by
    simpa (disch := omega) only [valueAt, dite_eq_left] using hf.2.2 j i hji hin
  constructor <;> dsimp only [verticalSlope, diagonalSlope] <;> linarith only [h]

/-- A sequence whose steps decrease on `[a, b]` has `g b ≤ g a`. -/
theorem le_of_step_le {α : Type*} [Preorder α] (g : ℕ → α) {a b : ℕ}
    (hab : a ≤ b) (h : ∀ k, a ≤ k → k < b → g (k + 1) ≤ g k) : g b ≤ g a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    exact (h b hab (Nat.lt_succ_self b)).trans
      (ih (fun k hk hkb => h k hk (hkb.trans (Nat.lt_succ_self b))))

/-- Vertical slopes decrease with both `i` and `i-j`. -/
theorem verticalSlope_le (hf : RhombusConcave f) {j0 i0 j i : ℕ}
    (h0 : j0 ≤ i0) (_h0n : i0 < n) (ht : j ≤ i) (htn : i < n)
    (hi : i0 ≤ i) (hd : i0 - j0 ≤ i - j) :
    verticalSlope f j i ≤ verticalSlope f j0 i0 := by
  let d := i - i0
  have hEnd : i0 + d = i := by omega
  have hShift : verticalSlope f (j0 + d) i ≤ verticalSlope f j0 i0 := by
    rw [← hEnd]
    simpa only [Nat.add_zero] using
      (le_of_step_le (fun k => verticalSlope f (j0 + k) (i0 + k)) (Nat.zero_le d)
        (fun k _ hk => by
          simpa only [Nat.add_assoc] using
            (horizontalRhombus_steps hf (j := j0 + k) (i := i0 + k)
              (by omega) (by omega)).1))
  have hRow : verticalSlope f j i ≤ verticalSlope f (j0 + d) i :=
    le_of_step_le (α := ℝᵒᵈ) (fun k => verticalSlope f k i)
      (show j ≤ j0 + d by omega)
      (fun k _ hk => (diagonalRhombus_steps hf (j := k) (by omega) htn).1)
  exact hRow.trans hShift

/-- Horizontal slopes decrease with `j` and increase with `i-j`. -/
theorem horizontalSlope_le (hf : RhombusConcave f) {j0 i0 j i : ℕ}
    (h0 : j0 < i0) (h0n : i0 ≤ n) (ht : j < i) (htn : i ≤ n)
    (hj : j0 ≤ j) (hd : i - j ≤ i0 - j0) :
    horizontalSlope f j i ≤ horizontalSlope f j0 i0 := by
  let r := j0 + (i - j)
  let d := j - j0
  have hRow : horizontalSlope f j0 r ≤ horizontalSlope f j0 i0 :=
    le_of_step_le (α := ℝᵒᵈ) (fun k => horizontalSlope f j0 k)
      (show r ≤ i0 by omega)
      (fun k hk hk' => (diagonalRhombus_steps hf (j := j0) (i := k) (by omega) (by omega)).2)
  have hShift : horizontalSlope f (j0 + d) (r + d) ≤ horizontalSlope f j0 r := by
    simpa only [Nat.add_zero] using
      (le_of_step_le (fun k => horizontalSlope f (j0 + k) (r + k)) (Nat.zero_le d)
        (fun k _ hk => by
          simpa only [Nat.add_assoc] using
            (verticalRhombus_steps hf (j := j0 + k) (i := r + k) (by omega) (by omega)).1))
  have hjEnd : j0 + d = j := by omega
  have hiEnd : r + d = i := by omega
  rw [hjEnd, hiEnd] at hShift
  exact hShift.trans hRow

/-- Diagonal slopes decrease with both `j` and `i`. -/
theorem diagonalSlope_le (hf : RhombusConcave f) {j0 i0 j i : ℕ}
    (h0 : j0 ≤ i0) (_h0n : i0 < n) (ht : j ≤ i) (htn : i < n)
    (hj : j0 ≤ j) (hi : i0 ≤ i) :
    diagonalSlope f j i ≤ diagonalSlope f j0 i0 := by
  have hCol : diagonalSlope f j0 i ≤ diagonalSlope f j0 i0 :=
    le_of_step_le (fun k => diagonalSlope f j0 k) hi
      (fun k hk hk' => (horizontalRhombus_steps hf (j := j0) (i := k) (by omega) (by omega)).2)
  have hRow : diagonalSlope f j i ≤ diagonalSlope f j0 i :=
    le_of_step_le (fun k => diagonalSlope f k i) hj
      (fun k _ hk => (verticalRhombus_steps hf (j := k) (by omega) htn).2)
  exact hRow.trans hCol

end QtSelection.LR.Hive.Saturation
