import QtSelection.LR.Hive.Measure.Planar.Presentation

/-!
# Integral segments and lattice flux

A half-open segment occupies the unit lattice edges between its endpoints.
Its outgoing density minus incoming density is its weight at the source,
the opposite at the target, and zero at every other lattice vertex.
-/

namespace QtSelection.LR.Hive.Measure

open Saturation

/-- Read the two natural chart coordinates as real coordinates. -/
def integerPoint (p : ℕ × ℕ) : ℝ × ℝ := (p.1, p.2)

/-- The contribution of one planar segment to a bounded lattice edge. -/
noncomputable def integerSegmentDensity (d : EdgeOrientation) (p q : ℕ × ℕ)
    (j i : ℕ) (w : ℝ) : ℝ :=
  open Classical in
  if OnSegment d (integerPoint p) (integerPoint q) (integerPoint (j, i)) then w else 0

private theorem integerIntervalDerivative {a b : ℕ} (hab : a < b) (t : ℕ) (w : ℝ) :
    (if a ≤ t ∧ t < b then w else 0) -
      (if 0 < t then if a ≤ t - 1 ∧ t - 1 < b then w else 0 else 0) =
        (if t = a then w else 0) - (if t = b then w else 0) := by
  split_ifs <;> first | omega | ring

private theorem integerIntervalDerivativeWithLine (line : Prop) [Decidable line]
    {a b : ℕ} (hab : a < b) (t : ℕ) (w : ℝ) :
    (if line ∧ a ≤ t ∧ t < b then w else 0) -
      (if 0 < t then if line ∧ a ≤ t - 1 ∧ t - 1 < b then w else 0 else 0) =
        (if line ∧ t = a then w else 0) - (if line ∧ t = b then w else 0) := by
  by_cases h : line
  · simpa only [h, true_and] using integerIntervalDerivative hab t w
  · simp [h]

private theorem onSegment_vertical_integer_iff (p q : ℕ × ℕ) (j i : ℕ) :
    OnSegment .vertical (integerPoint p) (integerPoint q) (integerPoint (j, i)) ↔
      j = p.1 ∧ p.2 ≤ i ∧ i < q.2 := by
  change ((j : ℝ) = (p.1 : ℝ) ∧ (p.2 : ℝ) ≤ (i : ℝ) ∧ (i : ℝ) < q.2) ↔ _
  simp only [Nat.cast_inj, Nat.cast_le, Nat.cast_lt]

private theorem onSegment_horizontal_integer_iff (p q : ℕ × ℕ) (j i : ℕ) :
    OnSegment .horizontal (integerPoint p) (integerPoint q) (integerPoint (j, i)) ↔
      i = p.2 ∧ p.1 ≤ j ∧ j < q.1 := by
  change ((i : ℝ) = (p.2 : ℝ) ∧ (p.1 : ℝ) ≤ (j : ℝ) ∧ (j : ℝ) < q.1) ↔ _
  simp only [Nat.cast_inj, Nat.cast_le, Nat.cast_lt]

private theorem onSegment_diagonal_integer_iff (p q : ℕ × ℕ) (j i : ℕ) :
    OnSegment .diagonal (integerPoint p) (integerPoint q) (integerPoint (j, i)) ↔
      (i : ℝ) - (j : ℝ) = (p.2 : ℝ) - (p.1 : ℝ) ∧ q.1 ≤ j ∧ j < p.1 := by
  change ((i : ℝ) - (j : ℝ) = (p.2 : ℝ) - (p.1 : ℝ) ∧ (q.1 : ℝ) ≤ (j : ℝ) ∧ (j : ℝ) < p.1) ↔ _
  simp only [Nat.cast_le, Nat.cast_lt]

/-- The vertical density difference is the weighted source indicator
minus the weighted target indicator. -/
theorem integerSegmentDensity_vertical_derivative {p q : ℕ × ℕ}
    (h : OrientedSegment .vertical (integerPoint p) (integerPoint q)) (j i : ℕ) (w : ℝ) :
    integerSegmentDensity .vertical p q j i w -
        (if 0 < i then integerSegmentDensity .vertical p q j (i - 1) w else 0) =
      (if (j, i) = p then w else 0) - (if (j, i) = q then w else 0) := by
  classical
  have hr : (p.1 : ℝ) = (q.1 : ℝ) := h.1
  have hpq : p.1 = q.1 := by exact_mod_cast hr
  have hlt : (p.2 : ℝ) < (q.2 : ℝ) := h.2
  have hOrd : p.2 < q.2 := by exact_mod_cast hlt
  simpa only [integerSegmentDensity, onSegment_vertical_integer_iff, Prod.ext_iff, ← hpq] using
    integerIntervalDerivativeWithLine (j = p.1) hOrd i w

/-- The horizontal density difference is the weighted source indicator
minus the weighted target indicator. -/
theorem integerSegmentDensity_horizontal_derivative {p q : ℕ × ℕ}
    (h : OrientedSegment .horizontal (integerPoint p) (integerPoint q)) (j i : ℕ) (w : ℝ) :
    integerSegmentDensity .horizontal p q j i w -
        (if 0 < j then integerSegmentDensity .horizontal p q (j - 1) i w else 0) =
      (if (j, i) = p then w else 0) - (if (j, i) = q then w else 0) := by
  classical
  have hr : (p.2 : ℝ) = (q.2 : ℝ) := h.1
  have hpq : p.2 = q.2 := by exact_mod_cast hr
  have hlt : (p.1 : ℝ) < (q.1 : ℝ) := h.2
  have hOrd : p.1 < q.1 := by exact_mod_cast hlt
  have hp : (j, i) = p ↔ i = p.2 ∧ j = p.1 := by rw [Prod.ext_iff, and_comm]
  have hq : (j, i) = q ↔ i = p.2 ∧ j = q.1 := by rw [Prod.ext_iff, and_comm, hpq]
  simpa only [integerSegmentDensity, onSegment_horizontal_integer_iff, hp, hq] using
    integerIntervalDerivativeWithLine (i = p.2) hOrd j w

/-- The diagonal has the reverse lattice orientation. Its outgoing edge
is the one based at the preceding lattice point. -/
theorem integerSegmentDensity_diagonal_derivative {p q : ℕ × ℕ}
    (h : OrientedSegment .diagonal (integerPoint p) (integerPoint q))
    (j i : ℕ) (hji : j ≤ i) (w : ℝ) :
    (if 0 < j then integerSegmentDensity .diagonal p q (j - 1) (i - 1) w else 0) -
        integerSegmentDensity .diagonal p q j i w =
      (if (j, i) = p then w else 0) - (if (j, i) = q then w else 0) := by
  classical
  have hr : (p.2 : ℝ) - (p.1 : ℝ) = (q.2 : ℝ) - (q.1 : ℝ) := h.1
  have hlt : (q.1 : ℝ) < (p.1 : ℝ) := h.2
  have hOrd : q.1 < p.1 := by exact_mod_cast hlt
  let line : Prop := (i : ℝ) - (j : ℝ) = (p.2 : ℝ) - (p.1 : ℝ)
  have hp : (j, i) = p ↔ line ∧ j = p.1 := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨hl, hJ⟩
      apply Prod.ext hJ
      change (i : ℝ) - (j : ℝ) = (p.2 : ℝ) - (p.1 : ℝ) at hl
      rw [hJ] at hl
      exact_mod_cast (sub_left_inj.mp hl)
  have hq : (j, i) = q ↔ line ∧ j = q.1 := by
    constructor
    · rintro rfl
      exact ⟨hr.symm, rfl⟩
    · rintro ⟨hl, hJ⟩
      apply Prod.ext hJ
      change (i : ℝ) - (j : ℝ) = (p.2 : ℝ) - (p.1 : ℝ) at hl
      rw [hJ, hr] at hl
      exact_mod_cast (sub_left_inj.mp hl)
  have hPrevious :
      (if 0 < j then integerSegmentDensity .diagonal p q (j - 1) (i - 1) w else 0) =
        (if 0 < j then if line ∧ q.1 ≤ j - 1 ∧ j - 1 < p.1 then w else 0 else 0) := by
    by_cases hj : 0 < j
    · have he : ((i - 1 : ℕ) : ℝ) - ((j - 1 : ℕ) : ℝ) = (i : ℝ) - (j : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_sub hj]
        ring
      simp only [ite_eq_left hj, integerSegmentDensity, onSegment_diagonal_integer_iff, he, line]
    · simp only [ite_eq_right hj]
  rw [hPrevious]
  simpa only [integerSegmentDensity, onSegment_diagonal_integer_iff, hp, hq, neg_sub, line] using
    congrArg (fun x : ℝ ↦ -x) (integerIntervalDerivativeWithLine line hOrd j w)

/-- A vertical segment in the triangle contributes only to valid vertical
unit edges, including those on the boundary. -/
theorem onSegment_vertical_integer_supported {n j i : ℕ} {p q : ℕ × ℕ}
    (h : OrientedSegment .vertical (integerPoint p) (integerPoint q))
    (hp : InTriangle (n : ℝ) (integerPoint p)) (hq : InTriangle (n : ℝ) (integerPoint q))
    (hx : OnSegment .vertical (integerPoint p) (integerPoint q) (integerPoint (j, i))) :
    j ≤ i ∧ i < n := by
  have hGrid : (j : ℝ) ≤ (i : ℝ) := (h.inTriangle_onSegment hp hq hx).2.1
  have hqI : (q.2 : ℝ) ≤ (n : ℝ) := hq.2.2
  refine ⟨by exact_mod_cast hGrid, ?_⟩
  exact ((onSegment_vertical_integer_iff p q j i).mp hx).2.2.trans_le (by exact_mod_cast hqI)

/-- A horizontal segment in the triangle contributes only to valid
horizontal unit edges. -/
theorem onSegment_horizontal_integer_supported {n j i : ℕ} {p q : ℕ × ℕ}
    (h : OrientedSegment .horizontal (integerPoint p) (integerPoint q))
    (hp : InTriangle (n : ℝ) (integerPoint p)) (hq : InTriangle (n : ℝ) (integerPoint q))
    (hx : OnSegment .horizontal (integerPoint p) (integerPoint q) (integerPoint (j, i))) :
    j < i ∧ i ≤ n := by
  have hGrid : (i : ℝ) ≤ (n : ℝ) := (h.inTriangle_onSegment hp hq hx).2.2
  have hqJI : (q.1 : ℝ) ≤ (q.2 : ℝ) := hq.2.1
  have hpq : (p.2 : ℝ) = (q.2 : ℝ) := h.1
  have he := (onSegment_horizontal_integer_iff p q j i).mp hx
  refine ⟨he.2.2.trans_le ?_, by exact_mod_cast hGrid⟩
  rw [he.1]
  exact_mod_cast (hqJI.trans_eq hpq.symm)

/-- A diagonal segment in the triangle contributes only to valid diagonal
unit edges. -/
theorem onSegment_diagonal_integer_supported {n j i : ℕ} {p q : ℕ × ℕ}
    (h : OrientedSegment .diagonal (integerPoint p) (integerPoint q))
    (hp : InTriangle (n : ℝ) (integerPoint p)) (hq : InTriangle (n : ℝ) (integerPoint q))
    (hx : OnSegment .diagonal (integerPoint p) (integerPoint q) (integerPoint (j, i))) :
    j ≤ i ∧ i < n := by
  have hGrid : (j : ℝ) ≤ (i : ℝ) := (h.inTriangle_onSegment hp hq hx).2.1
  have hpI : (p.2 : ℝ) ≤ (n : ℝ) := hp.2.2
  obtain ⟨hline, _, hJ⟩ := (onSegment_diagonal_integer_iff p q j i).mp hx
  have hlt : (j : ℝ) < (p.1 : ℝ) := by exact_mod_cast hJ
  have hi : (i : ℝ) < (n : ℝ) := by linarith
  exact ⟨by exact_mod_cast hGrid, by exact_mod_cast hi⟩

end QtSelection.LR.Hive.Measure
