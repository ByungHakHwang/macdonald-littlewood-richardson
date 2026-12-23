import QtSelection.LR.Hive.Measure.Planar.LatticePresentation
import QtSelection.LR.Hive.Measure.Planar.SegmentIncidence

/-!
# Line coordinates propagate along integral segments

A positive integral-endpoint segment is a chain of native unit edges.
If those edges preserve their line coordinate under a placement, the
two original endpoints preserve the same coordinate.
-/

namespace QtSelection.LR.Hive.Measure.LatticePresentation

open Saturation

variable {n : ℕ}

/-- Evaluate a displaced native vertex by its natural chart coordinates. -/
def placedAt (x : Vertex n → ℝ × ℝ) (j i : ℕ) : ℝ × ℝ :=
  if h : j ≤ i ∧ i ≤ n then x (Vertex.chart n j i h.1 h.2) else (0, 0)

theorem placedAt_native (x : Vertex n → ℝ × ℝ) (v : Vertex n) :
    placedAt x v.val.1.val v.val.2.val = x v := by
  rcases v with ⟨⟨j, i⟩, h⟩
  rw [placedAt, dite_eq_left ⟨h, Nat.le_of_lt_succ i.isLt⟩]
  rfl

private theorem eq_along_interval (φ : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ k, a ≤ k → k < b → φ k = φ (k + 1)) : φ a = φ b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    exact (ih (fun k hk hkb ↦ h k hk (hkb.trans (Nat.lt_succ_self _)))).trans
      (h b hb (Nat.lt_succ_self b))

private def lowEdge (d : EdgeOrientation) (j i : ℕ)
    (hChart : j ≤ i ∧ i ≤ n) (hEdge : valid n d j i) : Edge n :=
  ⟨(d, Vertex.chart n j i hChart.1 hChart.2), hEdge⟩

private theorem vertical_line_step {D : LatticeDensities ℝ} {x : Vertex n → ℝ × ℝ}
    (hLine : ∀ e : Edge n, 0 < edgeWeight D e →
      lineCoordinate e.val.1 (x (edgeSource e)) = lineCoordinate e.val.1 (x (edgeTarget e)))
    {j i : ℕ} (hj : j ≤ i) (hi : i < n) (hp : 0 < D.vertical j i) :
    lineCoordinate .vertical (placedAt x j i) = lineCoordinate .vertical (placedAt x j (i + 1)) := by
  rw [placedAt, dite_eq_left ⟨hj, hi.le⟩,
    placedAt, dite_eq_left ⟨hj.trans (Nat.le_succ _), Nat.succ_le_of_lt hi⟩]
  exact hLine (lowEdge .vertical j i ⟨hj, hi.le⟩ ⟨hj, hi⟩) hp

private theorem horizontal_line_step {D : LatticeDensities ℝ} {x : Vertex n → ℝ × ℝ}
    (hLine : ∀ e : Edge n, 0 < edgeWeight D e →
      lineCoordinate e.val.1 (x (edgeSource e)) = lineCoordinate e.val.1 (x (edgeTarget e)))
    {j i : ℕ} (hj : j < i) (hi : i ≤ n) (hp : 0 < D.horizontal j i) :
    lineCoordinate .horizontal (placedAt x j i) = lineCoordinate .horizontal (placedAt x (j + 1) i) := by
  rw [placedAt, dite_eq_left ⟨hj.le, hi⟩, placedAt, dite_eq_left ⟨Nat.succ_le_of_lt hj, hi⟩]
  exact hLine (lowEdge .horizontal j i ⟨hj.le, hi⟩ ⟨hj, hi⟩) hp

private theorem diagonal_line_step {D : LatticeDensities ℝ} {x : Vertex n → ℝ × ℝ}
    (hLine : ∀ e : Edge n, 0 < edgeWeight D e →
      lineCoordinate e.val.1 (x (edgeSource e)) = lineCoordinate e.val.1 (x (edgeTarget e)))
    {j i : ℕ} (hj : j ≤ i) (hi : i < n) (hp : 0 < D.diagonal j i) :
    lineCoordinate .diagonal (placedAt x j i) =
      lineCoordinate .diagonal (placedAt x (j + 1) (i + 1)) := by
  rw [placedAt, dite_eq_left ⟨hj, hi.le⟩,
    placedAt, dite_eq_left ⟨Nat.succ_le_succ hj, Nat.succ_le_of_lt hi⟩]
  exact (hLine (lowEdge .diagonal j i ⟨hj, hi.le⟩ ⟨hj, hi⟩) hp).symm

/-- The signed line equations on all positive native unit edges imply the
line equation of any positive integral-endpoint segment they subdivide. -/
theorem line_eq_of_integral_segment {D : LatticeDensities ℝ} {x : Vertex n → ℝ × ℝ}
    (hLine : ∀ e : Edge n, 0 < edgeWeight D e →
      lineCoordinate e.val.1 (x (edgeSource e)) = lineCoordinate e.val.1 (x (edgeTarget e)))
    {d : EdgeOrientation} {p q : ℕ × ℕ}
    (hAlign : OrientedSegment d (integerPoint p) (integerPoint q))
    (hp : InTriangle (n : ℝ) (integerPoint p)) (hq : InTriangle (n : ℝ) (integerPoint q))
    (hPositive : ∀ j i : ℕ,
      OnSegment d (integerPoint p) (integerPoint q) (integerPoint (j, i)) →
        0 < edgeDensity D d j i) :
    lineCoordinate d (placedAt x p.1 p.2) = lineCoordinate d (placedAt x q.1 q.2) := by
  have hpJ : p.1 ≤ p.2 := by
    have hh : (p.1 : ℝ) ≤ (p.2 : ℝ) := hp.2.1
    exact_mod_cast hh
  have hpI : p.2 ≤ n := by
    have hh : (p.2 : ℝ) ≤ (n : ℝ) := hp.2.2
    exact_mod_cast hh
  have hqJ : q.1 ≤ q.2 := by
    have hh : (q.1 : ℝ) ≤ (q.2 : ℝ) := hq.2.1
    exact_mod_cast hh
  have hqI : q.2 ≤ n := by
    have hh : (q.2 : ℝ) ≤ (n : ℝ) := hq.2.2
    exact_mod_cast hh
  cases d with
  | vertical =>
    have hE : p.1 = q.1 := by
      have h : (p.1 : ℝ) = q.1 := hAlign.1
      exact_mod_cast h
    have hOrd : p.2 < q.2 := by
      have h : (p.2 : ℝ) < q.2 := hAlign.2
      exact_mod_cast h
    rw [← hE]
    apply eq_along_interval (fun k ↦ lineCoordinate .vertical (placedAt x p.1 k)) hOrd.le
    intro k hk hu
    have hOn : OnSegment .vertical (integerPoint p) (integerPoint q) (integerPoint (p.1, k)) := by
      refine ⟨rfl, ?_, ?_⟩
      · change (p.2 : ℝ) ≤ (k : ℝ)
        exact_mod_cast hk
      · change (k : ℝ) < (q.2 : ℝ)
        exact_mod_cast hu
    exact vertical_line_step hLine (hpJ.trans hk) (hu.trans_le hqI) (hPositive _ _ hOn)
  | horizontal =>
    have hE : p.2 = q.2 := by
      have h : (p.2 : ℝ) = q.2 := hAlign.1
      exact_mod_cast h
    have hOrd : p.1 < q.1 := by
      have h : (p.1 : ℝ) < q.1 := hAlign.2
      exact_mod_cast h
    rw [← hE]
    apply eq_along_interval (fun k ↦ lineCoordinate .horizontal (placedAt x k p.2)) hOrd.le
    intro k hk hu
    have hOn : OnSegment .horizontal (integerPoint p) (integerPoint q) (integerPoint (k, p.2)) := by
      refine ⟨rfl, ?_, ?_⟩
      · change (p.1 : ℝ) ≤ (k : ℝ)
        exact_mod_cast hk
      · change (k : ℝ) < (q.1 : ℝ)
        exact_mod_cast hu
    have hk' : k < p.2 := hu.trans_le (hE.symm ▸ hqJ)
    exact horizontal_line_step hLine hk' hpI (hPositive _ _ hOn)
  | diagonal =>
    have hGap : p.2 + q.1 = q.2 + p.1 := by
      have h : (p.2 : ℝ) - (p.1 : ℝ) = (q.2 : ℝ) - (q.1 : ℝ) := hAlign.1
      have he : (p.2 : ℝ) + q.1 = (q.2 : ℝ) + p.1 := by linarith
      exact_mod_cast he
    have hOrd : q.1 < p.1 := by
      have h : (q.1 : ℝ) < p.1 := hAlign.2
      exact_mod_cast h
    let t := p.2 - p.1
    have hp₂ : p.2 = p.1 + t := by dsimp [t]; omega
    have hq₂ : q.2 = q.1 + t := by dsimp [t]; omega
    nth_rw 1 [hp₂]
    nth_rw 1 [hq₂]
    symm
    apply eq_along_interval (fun k ↦ lineCoordinate .diagonal (placedAt x k (k + t))) hOrd.le
    intro k hk hu
    have hOn : OnSegment .diagonal (integerPoint p) (integerPoint q) (integerPoint (k, k + t)) := by
      refine ⟨?_, ?_, ?_⟩
      · change ((k + t : ℕ) : ℝ) - (k : ℝ) = (p.2 : ℝ) - (p.1 : ℝ)
        rw [hp₂, Nat.cast_add, Nat.cast_add]
        ring
      · change (q.1 : ℝ) ≤ (k : ℝ)
        exact_mod_cast hk
      · change (k : ℝ) < (p.1 : ℝ)
        exact_mod_cast hu
    have hin : k + t < n := by omega
    simpa only [Nat.add_right_comm k 1 t] using
      (diagonal_line_step hLine (Nat.le_add_right _ _) hin (hPositive _ _ hOn))

end QtSelection.LR.Hive.Measure.LatticePresentation
