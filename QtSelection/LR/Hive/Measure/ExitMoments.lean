import QtSelection.LR.Hive.Measure.ExitFibre

/-!
# The weight and trace identities for lattice exits

The three sums of exit densities have the same value. The first moments
in the oriented coordinates of the three sides sum to the product of
this value and the side length. These are equations (2.1) and (2.2) in
Angiuli and Bercovici.
-/

namespace QtSelection.LR.Hive.Measure

variable {n : ℕ}

private theorem sum_forward_difference (p : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, (p (i + 1) - p (i + 2)) = p 1 - p (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    change p 1 - p (k + 1) + (p (k + 1) - p (k + 2)) = p 1 - p (k + 2)
    ring

private theorem sum_weighted_forward_difference (p : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, ((i : ℝ) + 1) * (p (i + 1) - p (i + 2)) =
      (∑ i ∈ Finset.range k, p (i + 1)) - (k : ℝ) * p (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    change (∑ i ∈ Finset.range k, p (i + 1)) - (k : ℝ) * p (k + 1) +
      ((k : ℝ) + 1) * (p (k + 1) - p (k + 2)) =
        ((∑ i ∈ Finset.range k, p (i + 1)) + p (k + 1)) - (k.succ : ℝ) * p (k + 2)
    push_cast
    ring

private theorem sum_successive_difference (p : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, (p (i + 1) - p i) = p k - p 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    change p k - p 0 + (p (k + 1) - p k) = p (k + 1) - p 0
    ring

private theorem sum_leftPart (f : Vertex n → ℝ) :
    ∑ i ∈ Finset.range n, leftPart f (i + 1) = valueAt f 0 n - valueAt f 0 0 := by
  rw [← sum_successive_difference (valueAt f 0)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hBounds : 0 < i + 1 ∧ i + 1 ≤ n := by have := Finset.mem_range.mp hi; omega
  simp [leftPart, hBounds]

private theorem sum_rightPart (f : Vertex n → ℝ) :
    ∑ i ∈ Finset.range n, rightPart f (i + 1) = valueAt f n n - valueAt f 0 n := by
  rw [← sum_successive_difference fun i ↦ valueAt f i n]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hBounds : 0 < i + 1 ∧ i + 1 ≤ n := by have := Finset.mem_range.mp hi; omega
  simp [rightPart, hBounds]

private theorem sum_outputPart (f : Vertex n → ℝ) :
    ∑ i ∈ Finset.range n, outputPart f (i + 1) = valueAt f n n - valueAt f 0 0 := by
  rw [← sum_successive_difference fun i ↦ valueAt f i i]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hBounds : 0 < i + 1 ∧ i + 1 ≤ n := by have := Finset.mem_range.mp hi; omega
  simp [outputPart, hBounds]

theorem sum_leftPart_add_sum_rightPart (f : Vertex n → ℝ) :
    (∑ i ∈ Finset.range n, leftPart f (i + 1)) + (∑ i ∈ Finset.range n, rightPart f (i + 1)) =
      ∑ i ∈ Finset.range n, outputPart f (i + 1) := by
  rw [sum_leftPart, sum_rightPart, sum_outputPart]
  ring

private theorem sum_positive_leftRay (f : Vertex n → ℝ) :
    ∑ i ∈ Finset.range n, leftRay f (i + 1) = leftPart f 1 := by
  simp only [leftRay, Nat.add_one_ne_zero, ite_false]
  rw [sum_forward_difference]
  simp [leftPart]

private theorem sum_positive_rightRay (f : Vertex n → ℝ) :
    ∑ i ∈ Finset.range n, rightRay f (i + 1) = rightPart f 1 := by
  simp only [rightRay, Nat.add_one_ne_zero, ite_false]
  rw [sum_forward_difference]
  simp [rightPart]

private theorem sum_positive_diagonalRay (f : Vertex n → ℝ) :
    ∑ i ∈ Finset.range n, diagonalRay f (i + 1) = outputPart f 1 := by
  simp only [diagonalRay, Nat.add_one_ne_zero, ite_false]
  rw [sum_forward_difference]
  simp [outputPart]

private theorem sum_weighted_leftRay (f : Vertex n → ℝ) :
    ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * leftRay f (i + 1) =
      ∑ i ∈ Finset.range n, leftPart f (i + 1) := by
  simp only [leftRay, Nat.add_one_ne_zero, ite_false]
  rw [sum_weighted_forward_difference]
  simp [leftPart]

private theorem sum_weighted_rightRay (f : Vertex n → ℝ) :
    ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * rightRay f (i + 1) =
      ∑ i ∈ Finset.range n, rightPart f (i + 1) := by
  simp only [rightRay, Nat.add_one_ne_zero, ite_false]
  rw [sum_weighted_forward_difference]
  simp [rightPart]

private theorem sum_weighted_diagonalRay (f : Vertex n → ℝ) :
    ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * diagonalRay f (i + 1) =
      ∑ i ∈ Finset.range n, outputPart f (i + 1) := by
  simp only [diagonalRay, Nat.add_one_ne_zero, ite_false]
  rw [sum_weighted_forward_difference]
  simp [outputPart]

namespace LatticeDensities

/-- Weight computed from the outgoing rays in the second direction. -/
def weight (d : LatticeDensities ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, d.diagonalExit (i + 1)

/-- The sum of densities on each of the other two sides is the same weight. -/
theorem weight_eq_total_exit_densities (d : LatticeDensities ℝ) (hs : d.Supported n) (hb : d.Balanced n) :
    d.leftExit 0 + (∑ i ∈ Finset.range n, d.leftExit (i + 1)) = d.weight n ∧
      d.rightExit 0 + (∑ i ∈ Finset.range n, d.rightExit (i + 1)) = d.weight n ∧
      d.diagonalExit 0 = 0 := by
  rw [← fromLabels_reconstruct d hs hb]
  let f := d.reconstruct n
  change leftRay f 0 + (∑ i ∈ Finset.range n, leftRay f (i + 1)) =
      (∑ i ∈ Finset.range n, diagonalRay f (i + 1)) ∧
    rightRay f 0 + (∑ i ∈ Finset.range n, rightRay f (i + 1)) =
      (∑ i ∈ Finset.range n, diagonalRay f (i + 1)) ∧ diagonalRay f 0 = 0
  rw [sum_positive_leftRay, sum_positive_rightRay, sum_positive_diagonalRay]
  simp [leftRay, rightRay, diagonalRay]

/-- The combined first moment of the three families of exit rays.
Coordinates start at A on AB, at B on BC, and at C on CA. -/
def exitMoment (d : LatticeDensities ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, ((i : ℝ) + 1) * d.leftExit (i + 1)) +
    (∑ i ∈ Finset.range n, ((i : ℝ) + 1) * d.rightExit (i + 1)) +
    (∑ i ∈ Finset.range n, ((n : ℝ) - ((i : ℝ) + 1)) * d.diagonalExit (i + 1))

/-- The exact trace equation, valid also for signed balanced lattice data. -/
theorem exitMoment_eq_size_mul_weight (d : LatticeDensities ℝ) (hs : d.Supported n)
    (hb : d.Balanced n) : d.exitMoment n = (n : ℝ) * d.weight n := by
  rw [← fromLabels_reconstruct d hs hb]
  let f := d.reconstruct n
  change (∑ i ∈ Finset.range n, ((i : ℝ) + 1) * leftRay f (i + 1)) +
    (∑ i ∈ Finset.range n, ((i : ℝ) + 1) * rightRay f (i + 1)) +
    (∑ i ∈ Finset.range n, ((n : ℝ) - ((i : ℝ) + 1)) * diagonalRay f (i + 1)) =
      (n : ℝ) * (∑ i ∈ Finset.range n, diagonalRay f (i + 1))
  rw [sum_weighted_leftRay, sum_weighted_rightRay, sum_leftPart_add_sum_rightPart]
  have hSplit : (∑ i ∈ Finset.range n, ((n : ℝ) - ((i : ℝ) + 1)) * diagonalRay f (i + 1)) =
      (∑ i ∈ Finset.range n, (n : ℝ) * diagonalRay f (i + 1)) -
      (∑ i ∈ Finset.range n, ((i : ℝ) + 1) * diagonalRay f (i + 1)) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  rw [hSplit, ← Finset.mul_sum, sum_weighted_diagonalRay]
  ring

/-- At positive size, the rays of positive oriented coordinate determine
all exits, including the three zero-coordinate rays. -/
theorem exits_eq_zero_of_positive_coordinate_rays_zero (d : LatticeDensities ℝ)
    (hn : 0 < n) (hs : d.Supported n) (hb : d.Balanced n)
    (hL : ∀ i, 0 < i → i ≤ n → d.leftExit i = 0)
    (hR : ∀ i, 0 < i → i ≤ n → d.rightExit i = 0)
    (hD : ∀ i, i < n → d.diagonalExit i = 0) :
    d.exits = 0 := by
  have hMoment : d.exitMoment n = 0 := by
    unfold exitMoment
    have hLeftSum : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * d.leftExit (i + 1) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hL _ (Nat.succ_pos _) (by have := Finset.mem_range.mp hi; omega), mul_zero]
    have hRightSum : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * d.rightExit (i + 1) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hR _ (Nat.succ_pos _) (by have := Finset.mem_range.mp hi; omega), mul_zero]
    rw [hLeftSum, hRightSum, zero_add, zero_add]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    by_cases he : i + 1 < n
    · rw [hD _ he, mul_zero]
    · have hIndex : i + 1 = n := by have := Finset.mem_range.mp hi; omega
      have hReal : (i : ℝ) + 1 = n := by exact_mod_cast hIndex
      rw [hReal, sub_self, zero_mul]
  have hWeight : d.weight n = 0 := by
    rw [exitMoment_eq_size_mul_weight d hs hb] at hMoment
    exact (mul_eq_zero.mp hMoment).resolve_left (by exact_mod_cast hn.ne')
  obtain ⟨hl, hr, _⟩ := weight_eq_total_exit_densities d hs hb
  have hLeftZero : d.leftExit 0 = 0 := by
    rw [hWeight, Finset.sum_eq_zero (fun i hi ↦
      hL _ (Nat.succ_pos _) (by have := Finset.mem_range.mp hi; omega)), add_zero] at hl
    exact hl
  have hRightZero : d.rightExit 0 = 0 := by
    rw [hWeight, Finset.sum_eq_zero (fun i hi ↦
      hR _ (Nat.succ_pos _) (by have := Finset.mem_range.mp hi; omega)), add_zero] at hr
    exact hr
  have hDiagonalLast : d.diagonalExit n = 0 := by
    rw [weight, Finset.sum_eq_single (n - 1)] at hWeight
    · simpa only [Nat.sub_add_cancel (Nat.succ_le_of_lt hn)] using hWeight
    · intro i hi hne
      exact hD _ (by have := Finset.mem_range.mp hi; omega)
    · intro hBad
      exact (hBad (Finset.mem_range.mpr (by omega))).elim
  change (d.leftExit, d.rightExit, d.diagonalExit) = (0, 0, 0)
  apply Prod.ext
  · funext i
    change d.leftExit i = 0
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact hLeftZero
    · exact (le_or_gt i n).elim (hL i hi) (hs.leftExit_zero i)
  · apply Prod.ext
    · funext i
      change d.rightExit i = 0
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact hRightZero
      · exact (le_or_gt i n).elim (hR i hi) (hs.rightExit_zero i)
    · funext i
      change d.diagonalExit i = 0
      rcases lt_trichotomy i n with hi | rfl | hi
      · exact hD _ hi
      · exact hDiagonalLast
      · exact hs.diagonalExit_zero _ hi

end LatticeDensities

end QtSelection.LR.Hive.Measure
