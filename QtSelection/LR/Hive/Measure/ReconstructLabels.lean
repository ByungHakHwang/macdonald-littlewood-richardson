module

public import QtSelection.LR.Hive.Measure
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel

/-!
# Reconstructing lattice labels from boundary parts and horizontal slacks

Column zero is the prefix sum of the first input parts. For each subsequent
column the top label comes from the second input parts, and each internal
horizontal slack gives a difference of successive labels in that column.
-/

@[expose] public section

namespace QtSelection.LR.Hive.Measure

variable {R : Type*} [AddCommGroup R]

/-- Sum the first `i` parts of a sequence with one-based indices. -/
def partPrefix (p : ℕ → R) (i : ℕ) : R := ∑ k ∈ Finset.range i, p (k + 1)

@[simp] theorem partPrefix_zero (p : ℕ → R) : partPrefix p 0 = 0 := by
  simp [partPrefix]

theorem partPrefix_succ (p : ℕ → R) (i : ℕ) :
    partPrefix p (i + 1) = partPrefix p i + p (i + 1) := by
  exact Finset.sum_range_succ _ i

/-- The part at a given coordinate is the suffix sum of the ray densities. -/
def raySuffixPart (n : ℕ) (ray : ℕ → R) (i : ℕ) : R :=
  ∑ k ∈ Finset.Ico i (n + 1), ray k

@[simp] theorem raySuffixPart_succ_last (n : ℕ) (ray : ℕ → R) :
    raySuffixPart n ray (n + 1) = 0 := by
  simp [raySuffixPart]

theorem raySuffixPart_sub_succ (n : ℕ) (ray : ℕ → R) {i : ℕ} (hin : i ≤ n) :
    raySuffixPart n ray i - raySuffixPart n ray (i + 1) = ray i := by
  unfold raySuffixPart
  rw [← Finset.insert_Ico_add_one_left_eq_Ico (show i < n + 1 by omega),
    Finset.sum_insert (by simp), add_sub_cancel_right]

/-- The label recurrence on natural-coordinate columns. -/
def reconstructColumn (n : ℕ) (l r : ℕ → R) (s : ℕ → ℕ → R) : ℕ → ℕ → R
  | 0, i => partPrefix l i
  | j + 1, i => partPrefix l n + partPrefix r (j + 1) +
      ∑ k ∈ Finset.Ico i n,
        (s j k - reconstructColumn n l r s j k + reconstructColumn n l r s j (k - 1))

/-- Recover normalized labels from arbitrary one-based input parts and
internal horizontal slacks. Only entries in the triangular grid are used. -/
def reconstructLabels (n : ℕ) (l r : ℕ → R) (s : ℕ → ℕ → R) : Vertex n → R :=
  fun p => reconstructColumn n l r s p.val.1.val p.val.2.val

theorem valueAt_reconstructLabels (n : ℕ) (l r : ℕ → R) (s : ℕ → ℕ → R)
    {j i : ℕ} (hji : j ≤ i) (hin : i ≤ n) :
    valueAt (reconstructLabels n l r s) j i = reconstructColumn n l r s j i := by
  rw [valueAt_chart _ hji hin]
  rfl

@[simp] theorem reconstructLabels_origin (n : ℕ) (l r : ℕ → R) (s : ℕ → ℕ → R) :
    reconstructLabels n l r s (Vertex.origin n) = 0 := by
  exact partPrefix_zero l

private theorem reconstructColumn_top (n : ℕ) (l r : ℕ → R) (s : ℕ → ℕ → R) (j : ℕ) :
    reconstructColumn n l r s j n = partPrefix l n + partPrefix r j := by
  cases j with
  | zero => simp [reconstructColumn]
  | succ j => simp [reconstructColumn]

/-- The first boundary recovers the chosen first input parts. -/
theorem leftPart_reconstructLabels (n : ℕ) (l r : ℕ → R) (s : ℕ → ℕ → R)
    {i : ℕ} (hi : 0 < i) (hin : i ≤ n) : leftPart (reconstructLabels n l r s) i = l i := by
  cases i with
  | zero => omega
  | succ i =>
      rw [leftPart, ite_eq_left ⟨hi, hin⟩,
        valueAt_reconstructLabels _ _ _ _ (by omega) hin,
        valueAt_reconstructLabels _ _ _ _ (by omega) (by omega)]
      change partPrefix l (i + 1) - partPrefix l i = l (i + 1)
      rw [partPrefix_succ, add_sub_cancel_left]

/-- The second boundary recovers the chosen second input parts. -/
theorem rightPart_reconstructLabels (n : ℕ) (l r : ℕ → R) (s : ℕ → ℕ → R)
    {i : ℕ} (hi : 0 < i) (hin : i ≤ n) : rightPart (reconstructLabels n l r s) i = r i := by
  cases i with
  | zero => omega
  | succ i =>
      rw [rightPart, ite_eq_left ⟨hi, hin⟩,
        valueAt_reconstructLabels _ _ _ _ hin le_rfl,
        valueAt_reconstructLabels _ _ _ _ (by omega) le_rfl,
        reconstructColumn_top, reconstructColumn_top]
      change partPrefix l n + partPrefix r (i + 1) - (partPrefix l n + partPrefix r i) =
        r (i + 1)
      rw [partPrefix_succ]
      abel

private theorem reconstructColumn_succ_eq_add (n : ℕ) (l r : ℕ → R) (s : ℕ → ℕ → R)
    {j i : ℕ} (hin : i < n) :
    reconstructColumn n l r s (j + 1) i = reconstructColumn n l r s (j + 1) (i + 1) +
      (s j i - reconstructColumn n l r s j i + reconstructColumn n l r s j (i - 1)) := by
  rw [reconstructColumn, reconstructColumn, ← Finset.insert_Ico_add_one_left_eq_Ico hin,
    Finset.sum_insert (by simp)]
  abel

/-- Horizontal rhombi recover the chosen slack on each internal edge. -/
theorem horizontalSlack_reconstructLabels (n : ℕ) (l r : ℕ → R) (s : ℕ → ℕ → R)
    {j i : ℕ} (hji : j < i) (hin : i < n) : horizontalSlack (reconstructLabels n l r s) j i = s j i := by
  rw [horizontalSlack,
    valueAt_reconstructLabels _ _ _ _ hji.le hin.le,
    valueAt_reconstructLabels _ _ _ _ (by omega) hin.le,
    valueAt_reconstructLabels _ _ _ _ (by omega) (by omega),
    valueAt_reconstructLabels _ _ _ _ (by omega) (by omega),
    reconstructColumn_succ_eq_add _ _ _ _ hin]
  abel

end QtSelection.LR.Hive.Measure
