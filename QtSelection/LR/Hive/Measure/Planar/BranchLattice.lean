import QtSelection.LR.Hive.Measure.Planar.IntegerSegments

/-!
# Lattice placement of branch points

A positive segment shares its line coordinate with the support of any
presentation of the same directional densities. Two distinct integral line
coordinates determine an integral point in the hive chart.
-/

namespace QtSelection.LR.Hive.Measure

open Saturation

private theorem onSegment_midpoint {d : EdgeOrientation} {p q : ℝ × ℝ}
    (h : OrientedSegment d p q) :
    OnSegment d p q ((p.1 + q.1) / 2, (p.2 + q.2) / 2) := by
  cases d <;> simp only [OrientedSegment, OnSegment, lineCoordinate] at h ⊢ <;>
    exact ⟨by linarith [h.1], by linarith [h.2], by linarith [h.2]⟩

private theorem integer_lineCoordinate (d : EdgeOrientation) (p : ℕ × ℕ) :
    ∃ z : ℤ, (z : ℝ) = lineCoordinate d (integerPoint p) := by
  cases d with
  | vertical => exact ⟨p.1, by simp [integerPoint, lineCoordinate]⟩
  | horizontal => exact ⟨p.2, by simp [integerPoint, lineCoordinate]⟩
  | diagonal => exact ⟨(p.2 : ℤ) - p.1, by simp [integerPoint, lineCoordinate]⟩

private theorem integerPoint_of_integral_lines {n : ℕ} {x : ℝ × ℝ}
    (hx : InTriangle (n : ℝ) x) {d e : EdgeOrientation} {a b : ℤ} (hne : d ≠ e)
    (hd : (a : ℝ) = lineCoordinate d x) (he : (b : ℝ) = lineCoordinate e x) :
    ∃ p : ℕ × ℕ, x = integerPoint p := by
  have h : ∃ j i : ℤ, (j : ℝ) = x.1 ∧ (i : ℝ) = x.2 := by
    cases d <;> cases e <;> try exact (hne rfl).elim
    all_goals simp only [lineCoordinate] at hd he
    · exact ⟨a, b, hd, he⟩
    · exact ⟨a, a + b, hd, by push_cast; linarith⟩
    · exact ⟨b, a, he, hd⟩
    · exact ⟨a - b, a, by push_cast; linarith, hd⟩
    · exact ⟨b, b + a, he, by push_cast; linarith⟩
    · exact ⟨b - a, b, by push_cast; linarith, he⟩
  obtain ⟨j, i, hj, hi⟩ := h
  have hj0 : 0 ≤ j := by exact_mod_cast (hj.symm ▸ hx.1)
  have hi0 : 0 ≤ i := by exact_mod_cast (hi.symm ▸ hx.1.trans hx.2.1)
  refine ⟨(j.toNat, i.toNat), Prod.ext ?_ ?_⟩
  · change x.1 = (j.toNat : ℝ)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hj0, hj]
  · change x.2 = (i.toNat : ℝ)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hi0, hi]

namespace PlanarPresentation

variable {n : ℕ} {V E W F : Type*} [Fintype E] [Fintype F]

/-- A positive segment contributes positive density on its half-open interval. -/
theorem densityAt_pos_of_segment (P : PlanarPresentation n V E)
    (e : E) (x : ℝ × ℝ)
    (hx : OnSegment (P.direction e) (P.point (P.source e)) (P.point (P.target e)) x)
    (hw : P.weight e ≠ 0) : 0 < P.densityAt (P.direction e) x := by
  classical
  apply lt_of_lt_of_le ((P.weight_nonneg e).lt_of_ne' hw)
  unfold densityAt
  have h := Finset.single_le_sum (f := fun a : E ↦
    if P.direction a = P.direction e ∧
      OnSegment (P.direction e) (P.point (P.source a)) (P.point (P.target a)) x
      then P.weight a else 0)
    (fun a _ ↦ by split_ifs <;> simp [P.weight_nonneg]) (Finset.mem_univ e)
  simpa [hx] using h

/-- Positive sampled density implies that a segment of that direction contains the point. -/
theorem exists_segment_of_densityAt_pos (P : PlanarPresentation n V E)
    {d : EdgeOrientation} {x : ℝ × ℝ} (hpos : 0 < P.densityAt d x) :
    ∃ e, P.direction e = d ∧
      OnSegment d (P.point (P.source e)) (P.point (P.target e)) x := by
  classical
  by_contra! h
  have hz : P.densityAt d x = 0 := by
    unfold densityAt
    apply Finset.sum_eq_zero
    intro e _
    apply ite_eq_right
    exact fun he ↦ h e he.1 he.2
  rw [hz] at hpos
  exact (lt_irrefl _ hpos)

/-- An oriented bounded segment of nonzero weight lies on an integral line
if its directional density is also presented by an integral placement. -/
theorem integral_line_of_nonzero_segment (P : PlanarPresentation n V E)
    (Q : PlanarPresentation n W F) (q : W → ℕ × ℕ)
    (hGrid : ∀ w, Q.point w = integerPoint (q w))
    (hEq : ∀ d x, P.densityAt d x = Q.densityAt d x)
    (e : E) (he : P.weight e ≠ 0) :
    ∃ z : ℤ, (z : ℝ) = lineCoordinate (P.direction e) (P.point (P.source e)) := by
  let p := P.point (P.source e)
  let r := P.point (P.target e)
  let x : ℝ × ℝ := ((p.1 + r.1) / 2, (p.2 + r.2) / 2)
  have hx : OnSegment (P.direction e) p r x := onSegment_midpoint (P.aligned e)
  have hQ := P.densityAt_pos_of_segment e x hx he
  rw [hEq] at hQ
  obtain ⟨f, _, hf⟩ := Q.exists_segment_of_densityAt_pos hQ
  have hl := hf.1.symm.trans hx.1
  rw [hGrid] at hl
  obtain ⟨z, hz⟩ := integer_lineCoordinate (P.direction e) (q (Q.source f))
  exact ⟨z, hz.trans hl⟩

/-- A positive ray or a positive incident bounded segment in the given direction. -/
def IncidentDirection (P : PlanarPresentation n V E) (v : V) (d : EdgeOrientation) : Prop :=
  P.ray d v ≠ 0 ∨
    ∃ e, P.weight e ≠ 0 ∧ P.direction e = d ∧ (P.source e = v ∨ P.target e = v)

/-- The query lies on the supporting line of a positive segment or ray of
the given direction. It need not have been listed as a presentation node. -/
def HasPositiveLine (P : PlanarPresentation n V E) (x : ℝ × ℝ) (d : EdgeOrientation) : Prop :=
  (∃ v, P.ray d v ≠ 0 ∧ lineCoordinate d (P.point v) = lineCoordinate d x) ∨
    ∃ e, P.weight e ≠ 0 ∧ P.direction e = d ∧
      lineCoordinate d (P.point (P.source e)) = lineCoordinate d x

theorem hasPositiveLine_of_incidentDirection (P : PlanarPresentation n V E)
    {v : V} {d : EdgeOrientation} (h : P.IncidentDirection v d) :
    P.HasPositiveLine (P.point v) d := by
  rcases h with hr | ⟨e, he, hd, hs | ht⟩
  · exact Or.inl ⟨v, hr, rfl⟩
  · exact Or.inr ⟨e, he, hd, by rw [hs]⟩
  · have ha := (P.aligned e).1
    rw [hd, ht] at ha
    exact Or.inr ⟨e, he, hd, ha⟩

variable [Fintype V]

private theorem positiveLine_integral (P : PlanarPresentation n V E)
    (Q : PlanarPresentation n W F) (q : W → ℕ × ℕ)
    (hGrid : ∀ w, Q.point w = integerPoint (q w))
    (hEq : ∀ d x, P.densityAt d x = Q.densityAt d x)
    {D : LatticeDensities ℝ} (hExits : P.HasExits D)
    {x : ℝ × ℝ} {d : EdgeOrientation} (h : P.HasPositiveLine x d) :
    ∃ z : ℤ, (z : ℝ) = lineCoordinate d x := by
  rcases h with ⟨v, hr, hv⟩ | ⟨e, he, hd, hx⟩
  · obtain ⟨j, i, hvi⟩ := P.exists_integral_rayPoint hExits hr
    rw [show P.point v = integerPoint (j, i) from hvi] at hv
    obtain ⟨z, hz⟩ := integer_lineCoordinate d (j, i)
    exact ⟨z, hz.trans hv⟩
  · obtain ⟨z, hz⟩ := P.integral_line_of_nonzero_segment Q q hGrid hEq e he
    rw [hd] at hz
    exact ⟨z, hz.trans hx⟩

/-- Every crossing of two distinct positive supporting lines in the closed
triangle lies on the lattice when the exits and a presentation of the
directional densities are integral. The crossing can be internal to
both of its un-subdivided segments. -/
theorem exists_gridPoint_of_positiveLines (P : PlanarPresentation n V E)
    (Q : PlanarPresentation n W F) (q : W → ℕ × ℕ)
    (hGrid : ∀ w, Q.point w = integerPoint (q w))
    (hEq : ∀ d x, P.densityAt d x = Q.densityAt d x)
    {D : LatticeDensities ℝ} (hExits : P.HasExits D)
    {x : ℝ × ℝ} (hx : InTriangle (n : ℝ) x) {d e : EdgeOrientation} (hne : d ≠ e)
    (hd : P.HasPositiveLine x d) (he : P.HasPositiveLine x e) :
    ∃ p : ℕ × ℕ, x = integerPoint p := by
  obtain ⟨a, ha⟩ := P.positiveLine_integral Q q hGrid hEq hExits hd
  obtain ⟨b, hb⟩ := P.positiveLine_integral Q q hGrid hEq hExits he
  exact integerPoint_of_integral_lines hx hne ha hb

end PlanarPresentation

end QtSelection.LR.Hive.Measure
