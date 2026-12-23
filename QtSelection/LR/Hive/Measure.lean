module

public import QtSelection.LR.Hive
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel

/-!
# The lattice measure of a hive

This uses the vertices `(j, i)` and the oriented directions `(0, 1)`, `(1, 0)`,
and `(-1, -1)`. The bounded edges are indexed by their endpoint
with the smaller coordinates. Interior edge densities are rhombus slacks.
The boundary-edge definitions use telescoped expressions for the sums of
slacks, and exterior rays are indexed by their starting points.
-/

@[expose] public section

namespace QtSelection.LR.Hive.Measure

variable {n : ℕ} {R : Type*} [AddCommGroup R]

/-- Evaluate a labelling at natural coordinates, extended by zero off the triangle. -/
def valueAt (f : Vertex n → R) (j i : ℕ) : R :=
  if h : j ≤ i ∧ i ≤ n then f (Vertex.chart n j i h.1 h.2) else 0

theorem valueAt_chart (f : Vertex n → R) {j i : ℕ} (hji : j ≤ i) (hin : i ≤ n) :
    valueAt f j i = f (Vertex.chart n j i hji hin) := by
  simp [valueAt, hji, hin]

/-- The slack on an internal edge from `(j,i)` to `(j,i+1)`. -/
def verticalSlack (f : Vertex n → R) (j i : ℕ) : R :=
  valueAt f j i + valueAt f j (i + 1) -
    (valueAt f (j - 1) i + valueAt f (j + 1) (i + 1))

/-- The slack on an internal edge from `(j,i)` to `(j+1,i)`. -/
def horizontalSlack (f : Vertex n → R) (j i : ℕ) : R :=
  valueAt f j i + valueAt f (j + 1) i -
    (valueAt f j (i - 1) + valueAt f (j + 1) (i + 1))

/-- The slack on an internal edge from `(j,i)` to `(j+1,i+1)`. -/
def diagonalSlack (f : Vertex n → R) (j i : ℕ) : R :=
  valueAt f j i + valueAt f (j + 1) (i + 1) -
    (valueAt f (j + 1) i + valueAt f j (i + 1))

/-- The input part on the side `AB`, using one-based indices and zero padding. -/
def leftPart (f : Vertex n → R) (i : ℕ) : R :=
  if 0 < i ∧ i ≤ n then valueAt f 0 i - valueAt f 0 (i - 1) else 0

/-- The input part on the side `BC`, using one-based indices and zero padding. -/
def rightPart (f : Vertex n → R) (i : ℕ) : R :=
  if 0 < i ∧ i ≤ n then valueAt f i n - valueAt f (i - 1) n else 0

/-- The output part on the side `AC`, using one-based indices and zero padding. -/
def outputPart (f : Vertex n → R) (i : ℕ) : R :=
  if 0 < i ∧ i ≤ n then valueAt f i i - valueAt f (i - 1) (i - 1) else 0

/-- Bounded-edge density in the first direction, zero if the edge is absent. -/
def verticalDensity (f : Vertex n → R) (j i : ℕ) : R :=
  if j ≤ i ∧ i < n then
    if j = 0 then outputPart f 1 + valueAt f 0 i - valueAt f 1 (i + 1)
    else verticalSlack f j i
  else 0

/-- Bounded-edge density in the second direction, zero if the edge is absent. -/
def horizontalDensity (f : Vertex n → R) (j i : ℕ) : R :=
  if j < i ∧ i ≤ n then
    if i = n then valueAt f j n - valueAt f j (n - 1)
    else horizontalSlack f j i
  else 0

/-- Bounded-edge density in the third direction, zero if the edge is absent. -/
def diagonalDensity (f : Vertex n → R) (j i : ℕ) : R :=
  if j ≤ i ∧ i < n then
    if j = i then valueAt f (i + 1) (i + 1) - valueAt f i (i + 1)
    else diagonalSlack f j i
  else 0

/-- The exiting ray parallel to the third direction on `AB`. -/
def leftRay (f : Vertex n → R) (i : ℕ) : R :=
  if i = 0 then outputPart f 1 - leftPart f 1 else leftPart f i - leftPart f (i + 1)

/-- The exiting ray parallel to the first direction on `BC`. -/
def rightRay (f : Vertex n → R) (j : ℕ) : R :=
  if j = 0 then outputPart f 1 - rightPart f 1 else rightPart f j - rightPart f (j + 1)

/-- The exiting ray parallel to the second direction on `AC`. -/
def diagonalRay (f : Vertex n → R) (i : ℕ) : R :=
  if i = 0 then 0 else outputPart f i - outputPart f (i + 1)

/-- The outgoing density minus the incoming density in the first direction. -/
def net₁ (f : Vertex n → R) (j i : ℕ) : R :=
  verticalDensity f j i + (if i = n then rightRay f j else 0) -
    (if 0 < i then verticalDensity f j (i - 1) else 0)

/-- The outgoing density minus the incoming density in the second direction. -/
def net₂ (f : Vertex n → R) (j i : ℕ) : R :=
  horizontalDensity f j i + (if j = i then diagonalRay f i else 0) -
    (if 0 < j then horizontalDensity f (j - 1) i else 0)

/-- The outgoing density minus the incoming density in the third direction. -/
def net₃ (f : Vertex n → R) (j i : ℕ) : R :=
  (if 0 < j then diagonalDensity f (j - 1) (i - 1) else 0) +
    (if j = 0 then leftRay f i else 0) - diagonalDensity f j i

/-- The three oriented net densities agree at a lattice vertex. -/
def BalancedAt (f : Vertex n → R) (j i : ℕ) : Prop :=
  net₁ f j i = net₂ f j i ∧ net₂ f j i = net₃ f j i

private theorem balanced_internal (f : Vertex n → R) {j i : ℕ}
    (hj : 0 < j) (hji : j < i) (hin : i < n) : BalancedAt f j i := by
  have h₁ : (j - 1) + 1 = j := by omega
  have h₂ : (i - 1) + 1 = i := by omega
  simp (disch := omega) [BalancedAt, net₁, net₂, net₃, verticalDensity, horizontalDensity,
    diagonalDensity, verticalSlack, horizontalSlack, diagonalSlack, ite_eq_left, ite_eq_right, h₁, h₂]
  exact ⟨by abel, by abel⟩

private theorem balanced_left (f : Vertex n → R) {i : ℕ}
    (hi : 0 < i) (hin : i < n) : BalancedAt f 0 i := by
  have h₂ : (i - 1) + 1 = i := by omega
  simp (disch := omega) [BalancedAt, net₁, net₂, net₃, verticalDensity, horizontalDensity,
    diagonalDensity, horizontalSlack, diagonalSlack, leftRay, leftPart, ite_eq_left, ite_eq_right, h₂]
  exact ⟨by abel, by abel⟩

private theorem balanced_right (f : Vertex n → R) {j : ℕ}
    (hj : 0 < j) (hjn : j < n) : BalancedAt f j n := by
  have h₁ : (j - 1) + 1 = j := by omega
  have h₂ : (n - 1) + 1 = n := by omega
  simp (disch := omega) [BalancedAt, net₁, net₂, net₃, verticalDensity, horizontalDensity,
    diagonalDensity, verticalSlack, diagonalSlack, rightRay, rightPart, ite_eq_left, ite_eq_right, h₁, h₂]
  exact ⟨by abel, by abel⟩

private theorem balanced_diagonal (f : Vertex n → R) {i : ℕ}
    (hi : 0 < i) (hin : i < n) : BalancedAt f i i := by
  have h₂ : (i - 1) + 1 = i := by omega
  simp (disch := omega) [BalancedAt, net₁, net₂, net₃, verticalDensity, horizontalDensity,
    diagonalDensity, verticalSlack, horizontalSlack, diagonalRay, outputPart, ite_eq_left, ite_eq_right, h₂]
  exact ⟨by abel, by abel⟩

private theorem balanced_origin (f : Vertex n → R) : BalancedAt f 0 0 := by
  cases n with
  | zero =>
      simp [BalancedAt, net₁, net₂, net₃, verticalDensity, horizontalDensity, diagonalDensity,
        leftRay, rightRay, diagonalRay, leftPart, rightPart, outputPart]
  | succ n =>
      simp [BalancedAt, net₁, net₂, net₃, verticalDensity, horizontalDensity, diagonalDensity,
        leftRay, diagonalRay, leftPart, outputPart]

private theorem balanced_cornerB (f : Vertex n → R) (hn : 0 < n) : BalancedAt f 0 n := by
  have h₂ : (n - 1) + 1 = n := by omega
  simp (disch := omega) [BalancedAt, net₁, net₂, net₃, verticalDensity, horizontalDensity,
    diagonalDensity, rightRay, leftRay, leftPart, rightPart, outputPart, ite_eq_left, ite_eq_right, h₂]
  abel

private theorem balanced_cornerC (f : Vertex n → R) (hn : 0 < n) : BalancedAt f n n := by
  have h₂ : (n - 1) + 1 = n := by omega
  simp (disch := omega) [BalancedAt, net₁, net₂, net₃, verticalDensity, horizontalDensity,
    diagonalDensity, rightRay, diagonalRay, rightPart, outputPart, ite_eq_left, ite_eq_right, h₂]

/-- The density formulas satisfy the balance equations at every vertex, before
any assumptions on the labelling or the signs of the densities are imposed. -/
theorem balanced (f : Vertex n → R) {j i : ℕ} (hji : j ≤ i) (hin : i ≤ n) :
    BalancedAt f j i := by
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi
  · have : j = 0 := by omega
    subst j
    exact balanced_origin f
  rcases eq_or_lt_of_le hin with rfl | hin
  · rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
    · exact balanced_cornerB f hi
    rcases eq_or_lt_of_le hji with rfl | hji
    · exact balanced_cornerC f hi
    · exact balanced_right f hj hji
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
  · exact balanced_left f hi hin
  rcases eq_or_lt_of_le hji with rfl | hji
  · exact balanced_diagonal f hi hin
  · exact balanced_internal f hj hji hin

/-- The left-side edge density is the sum of second-direction slacks
at the preceding positive coordinates, including the edge's initial vertex. -/
theorem verticalDensity_left_eq_sum (f : Vertex n → R) {i : ℕ} (hin : i < n) :
    verticalDensity f 0 i = ∑ k ∈ Finset.range i, horizontalSlack f 0 (k + 1) := by
  let g (k : ℕ) := valueAt f 0 k - valueAt f 1 (k + 1)
  calc
    verticalDensity f 0 i = g i - g 0 := by
      simp (disch := omega) [g, verticalDensity, outputPart, ite_eq_left]
      abel
    _ = ∑ k ∈ Finset.range i, (g (k + 1) - g k) := (Finset.sum_range_sub g i).symm
    _ = ∑ k ∈ Finset.range i, horizontalSlack f 0 (k + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [g, horizontalSlack]
      abel

/-- The right-side edge density is the bottom left part plus the preceding
third-direction slacks. -/
theorem horizontalDensity_right_eq_sum (f : Vertex n → R) {j : ℕ} (hjn : j < n) :
    horizontalDensity f j n = leftPart f n +
      ∑ k ∈ Finset.range j, diagonalSlack f k (n - 1) := by
  let g (k : ℕ) := valueAt f k n - valueAt f k (n - 1)
  have hn : 0 < n := by omega
  have h : (n - 1) + 1 = n := by omega
  calc
    horizontalDensity f j n = leftPart f n + (g j - g 0) := by
      simp [horizontalDensity, leftPart, g, hjn, hn]
    _ = leftPart f n + ∑ k ∈ Finset.range j, (g (k + 1) - g k) := by
      rw [Finset.sum_range_sub]
    _ = _ := by
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [g, diagonalSlack, h]
      abel

/-- The diagonal edge density is the last right part plus the succeeding
first-direction slacks. -/
theorem diagonalDensity_diagonal_eq_sum (f : Vertex n → R) {i : ℕ} (hin : i < n) :
    diagonalDensity f i i = rightPart f n +
      ∑ k ∈ Finset.Ico (i + 1) n, verticalSlack f k k := by
  let g (k : ℕ) := valueAt f k k - valueAt f (k - 1) k
  have hn : 0 < n := by omega
  calc
    diagonalDensity f i i = rightPart f n + (g (i + 1) - g n) := by
      simp [diagonalDensity, rightPart, g, hin, hn]
    _ = rightPart f n + ∑ k ∈ Finset.Ico (i + 1) n, -(g (k + 1) - g k) := by
      rw [Finset.sum_neg_distrib, Finset.sum_Ico_sub g (by omega), neg_sub]
    _ = _ := by
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [g, verticalSlack]
      abel

/-- A non-corner left ray is the sum of the two interior densities next to it. -/
theorem leftRay_eq_slacks (f : Vertex n → R) {i : ℕ} (hi : 0 < i) (hin : i < n) :
    leftRay f i = horizontalSlack f 0 i + diagonalSlack f 0 i := by
  simp (disch := omega) [leftRay, leftPart, horizontalSlack, diagonalSlack, ite_eq_left,
    ite_eq_right]
  abel

/-- A non-corner right ray is the sum of the two interior densities next to it. -/
theorem rightRay_eq_slacks (f : Vertex n → R) {j : ℕ} (hj : 0 < j) (hjn : j < n) :
    rightRay f j = verticalSlack f j (n - 1) + diagonalSlack f (j - 1) (n - 1) := by
  have h₁ : (j - 1) + 1 = j := by omega
  have h₂ : (n - 1) + 1 = n := by omega
  simp (disch := omega) [rightRay, rightPart, verticalSlack, diagonalSlack, h₁, h₂,
    ite_eq_left, ite_eq_right]
  abel

/-- A non-corner diagonal ray is the sum of the two interior densities next to it. -/
theorem diagonalRay_eq_slacks (f : Vertex n → R) {i : ℕ} (hi : 0 < i) (hin : i < n) :
    diagonalRay f i = horizontalSlack f (i - 1) i + verticalSlack f i i := by
  have h : (i - 1) + 1 = i := by omega
  simp (disch := omega) [diagonalRay, outputPart, horizontalSlack, verticalSlack, h,
    ite_eq_left, ite_eq_right]
  abel

/-- The initial left ray has the density of the first diagonal edge. -/
theorem leftRay_zero_eq_density (f : Vertex n → R) (hn : 0 < n) :
    leftRay f 0 = diagonalDensity f 0 0 := by
  simp (disch := omega) [leftRay, outputPart, leftPart, diagonalDensity, ite_eq_left]

/-- The terminal left ray has density the last left part. -/
theorem leftRay_last (f : Vertex n → R) (hn : 0 < n) : leftRay f n = leftPart f n := by
  simp [leftRay, leftPart, Nat.ne_of_gt hn]

/-- The initial right ray adds the last left part to the terminal left edge. -/
theorem rightRay_zero_eq_density (f : Vertex n → R) (hn : 0 < n) :
    rightRay f 0 = leftPart f n + verticalDensity f 0 (n - 1) := by
  have h : (n - 1) + 1 = n := by omega
  simp (disch := omega) [rightRay, rightPart, leftPart, verticalDensity, h, ite_eq_left]
  abel

/-- The terminal right ray has density the last right part. -/
theorem rightRay_last (f : Vertex n → R) (hn : 0 < n) : rightRay f n = rightPart f n := by
  simp [rightRay, rightPart, Nat.ne_of_gt hn]

/-- The terminal diagonal ray adds the last right part to the terminal right edge. -/
theorem diagonalRay_last_eq_density (f : Vertex n → R) (hn : 0 < n) :
    diagonalRay f n = rightPart f n + horizontalDensity f (n - 1) n := by
  simp (disch := omega) [diagonalRay, outputPart, rightPart, horizontalDensity,
    ite_eq_left, ite_eq_right]

/-- Recover the left part at a positive coordinate from the corresponding ray suffix. -/
theorem leftPart_eq_sum_rays (f : Vertex n → R) {i : ℕ} (hi : 0 < i) (hin : i ≤ n) :
    leftPart f i = leftPart f n + ∑ k ∈ Finset.Ico i n, leftRay f k := by
  calc
    leftPart f i = leftPart f n - (leftPart f n - leftPart f i) := by abel
    _ = leftPart f n - ∑ k ∈ Finset.Ico i n, (leftPart f (k + 1) - leftPart f k) := by
      rw [Finset.sum_Ico_sub _ hin]
    _ = _ := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ≠ 0 := Nat.ne_of_gt (hi.trans_le (Finset.mem_Ico.mp hk).1)
      simp [leftRay, hk', neg_sub]

/-- Recover the right part at a positive coordinate from the corresponding ray suffix. -/
theorem rightPart_eq_sum_rays (f : Vertex n → R) {i : ℕ} (hi : 0 < i) (hin : i ≤ n) :
    rightPart f i = rightPart f n + ∑ k ∈ Finset.Ico i n, rightRay f k := by
  calc
    rightPart f i = rightPart f n - (rightPart f n - rightPart f i) := by abel
    _ = rightPart f n - ∑ k ∈ Finset.Ico i n, (rightPart f (k + 1) - rightPart f k) := by
      rw [Finset.sum_Ico_sub _ hin]
    _ = _ := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ≠ 0 := Nat.ne_of_gt (hi.trans_le (Finset.mem_Ico.mp hk).1)
      simp [rightRay, hk', neg_sub]

end QtSelection.LR.Hive.Measure
