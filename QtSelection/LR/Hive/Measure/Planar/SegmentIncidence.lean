import QtSelection.LR.Hive.Measure.Planar.IntegerSegments

/-!
# Closed-segment incidence in the triangular chart

A directed segment has a fixed line coordinate and a strictly increasing
coordinate along it. These coordinates describe all endpoint and
intersection relations used when subdividing a planar presentation.
-/

namespace QtSelection.LR.Hive.Measure

open Saturation

/-- The longitudinal coordinate that increases in the given orientation. -/
def segmentProgress (d : EdgeOrientation) (x : ℝ × ℝ) : ℝ :=
  match d with
  | .vertical => x.2
  | .horizontal => x.1
  | .diagonal => -x.1

theorem eq_of_lineCoordinate_and_segmentProgress (d : EdgeOrientation) {x y : ℝ × ℝ}
    (h₁ : lineCoordinate d x = lineCoordinate d y) (h₂ : segmentProgress d x = segmentProgress d y) :
    x = y := by
  cases d <;> simp only [lineCoordinate, segmentProgress] at h₁ h₂ <;> apply Prod.ext <;> linarith

theorem OrientedSegment.segmentProgress_lt {d : EdgeOrientation} {p q : ℝ × ℝ}
    (h : OrientedSegment d p q) : segmentProgress d p < segmentProgress d q := by
  cases d
  · exact h.2
  · exact h.2
  · exact neg_lt_neg h.2

private theorem lineCoordinate_combo (d : EdgeOrientation) (α β : ℝ) (p q : ℝ × ℝ) :
    lineCoordinate d (α • p + β • q) =
      α * lineCoordinate d p + β * lineCoordinate d q := by
  cases d <;> simp [lineCoordinate, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

private theorem segmentProgress_combo (d : EdgeOrientation) (α β : ℝ) (p q : ℝ × ℝ) :
    segmentProgress d (α • p + β • q) =
      α * segmentProgress d p + β * segmentProgress d q := by
  cases d <;> simp [segmentProgress, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

/-- Membership in the closed geometric segment is equivalent to the line
equation and the two longitudinal inequalities. -/
theorem OrientedSegment.mem_segment_iff {d : EdgeOrientation} {p q x : ℝ × ℝ}
    (h : OrientedSegment d p q) :
    x ∈ segment ℝ p q ↔
      lineCoordinate d x = lineCoordinate d p ∧
        segmentProgress d p ≤ segmentProgress d x ∧ segmentProgress d x ≤ segmentProgress d q := by
  constructor
  · rintro ⟨α, β, hα, hβ, hs, rfl⟩
    rw [lineCoordinate_combo, segmentProgress_combo, ← h.1, ← add_mul, hs, one_mul]
    refine ⟨rfl, ?_, ?_⟩
    · calc
        segmentProgress d p = α * segmentProgress d p + β * segmentProgress d p := by
          rw [← add_mul, hs, one_mul]
        _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left h.segmentProgress_lt.le hβ) _
    · calc
        _ ≤ α * segmentProgress d q + β * segmentProgress d q :=
          add_le_add_left (mul_le_mul_of_nonneg_left h.segmentProgress_lt.le hα) _
        _ = _ := by rw [← add_mul, hs, one_mul]
  · rintro ⟨hLine, hLow, hHigh⟩
    let l := segmentProgress d p
    let u := segmentProgress d q
    let t := segmentProgress d x
    let β := (t - l) / (u - l)
    let α := 1 - β
    have hGap : 0 < u - l := sub_pos.mpr h.segmentProgress_lt
    have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr hLow) hGap.le
    have hβ₁ : β ≤ 1 := (div_le_one hGap).mpr (sub_le_sub_right hHigh _)
    have hα : 0 ≤ α := sub_nonneg.mpr hβ₁
    have hSum : α + β = 1 := sub_add_cancel _ _
    refine ⟨α, β, hα, hβ, hSum, ?_⟩
    apply eq_of_lineCoordinate_and_segmentProgress d
    · rw [lineCoordinate_combo, ← h.1, ← add_mul, hSum, one_mul, hLine]
    · rw [segmentProgress_combo]
      have hB : β * (u - l) = t - l := div_mul_cancel₀ _ hGap.ne'
      change α * l + β * u = t
      dsimp only [α]
      linear_combination hB

/-- If two oriented parallel segments contain a common point, the start
of one lies in the closed other segment. -/
theorem source_mem_segment_or_source_mem_segment {d : EdgeOrientation} {p q r s x : ℝ × ℝ}
    (hpq : OrientedSegment d p q) (hrs : OrientedSegment d r s)
    (hx : x ∈ segment ℝ p q) (hy : x ∈ segment ℝ r s) :
    p ∈ segment ℝ r s ∨ r ∈ segment ℝ p q := by
  obtain ⟨hXp, hPLo, hPHi⟩ := hpq.mem_segment_iff.mp hx
  obtain ⟨hXr, hRLo, hRHi⟩ := hrs.mem_segment_iff.mp hy
  rcases le_total (segmentProgress d p) (segmentProgress d r) with h | h
  · exact Or.inr (hpq.mem_segment_iff.mpr ⟨hXr.symm.trans hXp, h, hRLo.trans hPHi⟩)
  · exact Or.inl (hrs.mem_segment_iff.mpr ⟨hXp.symm.trans hXr, h, hPLo.trans hRHi⟩)

/-- The high-coordinate endpoint of a native unit edge. -/
def unitUpperPoint (d : EdgeOrientation) (j i : ℕ) : ℝ × ℝ :=
  match d with
  | .vertical => integerPoint (j, i + 1)
  | .horizontal => integerPoint (j + 1, i)
  | .diagonal => integerPoint (j + 1, i + 1)

/-- A unit edge read at its integral low-coordinate point is covered by
the closed integral-endpoint segment that contributed its sample. -/
theorem integerPoint_unit_mem_segment {d : EdgeOrientation} {p q : ℕ × ℕ} {j i : ℕ}
    (h : OrientedSegment d (integerPoint p) (integerPoint q))
    (hx : OnSegment d (integerPoint p) (integerPoint q) (integerPoint (j, i))) :
    integerPoint (j, i) ∈ segment ℝ (integerPoint p) (integerPoint q) ∧
      unitUpperPoint d j i ∈ segment ℝ (integerPoint p) (integerPoint q) := by
  constructor
  · apply h.mem_segment_iff.mpr
    refine ⟨hx.1, ?_⟩
    cases d
    · exact ⟨hx.2.1, hx.2.2.le⟩
    · exact ⟨hx.2.1, hx.2.2.le⟩
    · exact ⟨neg_le_neg hx.2.2.le, neg_le_neg hx.2.1⟩
  · apply h.mem_segment_iff.mpr
    cases d with
    | vertical =>
      have he : (j : ℝ) = p.1 := hx.1
      have hlo : (p.2 : ℝ) ≤ i := hx.2.1
      have hhi : (i : ℝ) < q.2 := hx.2.2
      have hi : i + 1 ≤ q.2 := Nat.succ_le_of_lt (by exact_mod_cast hhi)
      have hi₀ : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ i
      have hi₁ : ((i + 1 : ℕ) : ℝ) ≤ q.2 := by exact_mod_cast hi
      exact ⟨he, hlo.trans hi₀, hi₁⟩
    | horizontal =>
      have he : (i : ℝ) = p.2 := hx.1
      have hlo : (p.1 : ℝ) ≤ j := hx.2.1
      have hhi : (j : ℝ) < q.1 := hx.2.2
      have hj : j + 1 ≤ q.1 := Nat.succ_le_of_lt (by exact_mod_cast hhi)
      have hj₀ : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
      have hj₁ : ((j + 1 : ℕ) : ℝ) ≤ q.1 := by exact_mod_cast hj
      exact ⟨he, hlo.trans hj₀, hj₁⟩
    | diagonal =>
      have he : (i : ℝ) - (j : ℝ) = (p.2 : ℝ) - (p.1 : ℝ) := hx.1
      have hlo : (q.1 : ℝ) ≤ j := hx.2.1
      have hhi : (j : ℝ) < p.1 := hx.2.2
      have hj : j + 1 ≤ p.1 := Nat.succ_le_of_lt (by exact_mod_cast hhi)
      have hj₀ : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
      have hj₁ : ((j + 1 : ℕ) : ℝ) ≤ p.1 := by exact_mod_cast hj
      refine ⟨?_, neg_le_neg hj₁, neg_le_neg (hlo.trans hj₀)⟩
      simp only [lineCoordinate, unitUpperPoint, integerPoint, Nat.cast_add, Nat.cast_one]
      linarith

end QtSelection.LR.Hive.Measure
