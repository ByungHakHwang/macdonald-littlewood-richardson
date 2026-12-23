import QtSelection.LR.Hive.Measure.Planar.GridSampleFlux

/-!
# Flux and support of planar measures with lattice branches

Away from a branch, balance forces the directional flux to vanish.
Summing the bounded flux on an entire line then rules out positive exit
rays on lines that have no lattice point.
-/

namespace QtSelection.LR.Hive.Measure.PlanarPresentation

open Saturation LatticePresentation

variable {n : ℕ} {V E : Type*} [Fintype V] [Fintype E]

/-- Every node with three distinct positive incident directions lies on
the lattice. In particular this follows if every point with three
positive half-lines lies on the lattice. -/
def HasLatticeBranches (P : PlanarPresentation n V E) : Prop :=
  ∀ v, (∀ d, P.IncidentDirection v d) → IsLatticePoint (P.point v)

omit [Fintype V] in
theorem HasLatticeBranches.flux_eq_zero_off_lattice {P : PlanarPresentation n V E}
    (h : P.HasLatticeBranches) (hBal : P.Balanced)
    {v : V} (hv : ¬ IsLatticePoint (P.point v)) (d : EdgeOrientation) : P.flux d v = 0 := by
  by_contra hFlux
  have hEqual (e : EdgeOrientation) : P.flux e v = P.flux d v := by
    have hV := (hBal v).1
    have hH := (hBal v).2
    cases e <;> cases d <;> simp only [hV, hH]
  exact hv (h v fun e ↦ P.incidentDirection_of_flux_ne_zero (hEqual e ▸ hFlux))

/-- Coordinates on a line, with the line label first and the increasing
axis coordinate second. -/
def pointOnLine {R : Type*} [Add R] (d : EdgeOrientation) (c a : R) : R × R :=
  match d with
  | .vertical => (c, a)
  | .horizontal => (a, c)
  | .diagonal => (a, a + c)

@[simp] theorem lineCoordinate_pointOnLine (d : EdgeOrientation) (c a : ℝ) :
    lineCoordinate d (pointOnLine d c a) = c := by
  cases d <;> simp [lineCoordinate, pointOnLine]

@[simp] theorem prefixAxis_pointOnLine (d : EdgeOrientation) (c a : ℝ) :
    prefixAxis d (pointOnLine d c a) = a := by cases d <;> rfl

theorem prefixAxis_bounds_of_inside (d : EdgeOrientation) {x : ℝ × ℝ}
    (hx : InTriangle (n : ℝ) x) : 0 ≤ prefixAxis d x ∧ prefixAxis d x ≤ n := by
  cases d
  · exact ⟨hx.1.trans hx.2.1, hx.2.2⟩
  · exact ⟨hx.1, hx.2.1.trans hx.2.2⟩
  · exact ⟨hx.1, hx.2.1.trans hx.2.2⟩

theorem nat_lineCoordinate_of_latticePoint (d : EdgeOrientation) {x : ℝ × ℝ}
    (hx : InTriangle (n : ℝ) x) (hGrid : IsLatticePoint x) :
    ∃ c : ℕ, (c : ℝ) = lineCoordinate d x := by
  obtain ⟨⟨j, i⟩, rfl⟩ := hGrid
  cases d with
  | vertical => exact ⟨j, rfl⟩
  | horizontal => exact ⟨i, rfl⟩
  | diagonal =>
    have hOrder := hx.2.1
    change (j : ℝ) ≤ i at hOrder
    have hij : j ≤ i := by exact_mod_cast hOrder
    exact ⟨i - j, Nat.cast_sub hij⟩

omit [Fintype V] in
private theorem latticePoint_of_anchored_ray_nat_line (P : PlanarPresentation n V E)
    {v : V} {d : EdgeOrientation} (hr : P.ray d v ≠ 0) {c : ℕ}
    (hc : (c : ℝ) = lineCoordinate d (P.point v)) : IsLatticePoint (P.point v) := by
  cases d with
  | vertical => exact ⟨(c, n), Prod.ext hc.symm (P.right_anchor v hr)⟩
  | horizontal =>
    exact ⟨(c, c), Prod.ext ((P.diagonal_anchor v hr).trans hc.symm) hc.symm⟩
  | diagonal =>
    have hz := P.left_anchor v hr
    change (c : ℝ) = (P.point v).2 - (P.point v).1 at hc
    rw [hz, sub_zero] at hc
    exact ⟨(0, c), Prod.ext (by simpa [integerPoint] using hz) hc.symm⟩

open Classical in
private theorem sum_bounded_flux_on_line_eq_zero (P : PlanarPresentation n V E)
    (d : EdgeOrientation) (c : ℝ) :
    (∑ v, if c = lineCoordinate d (P.point v) then P.flux d v - P.ray d v else 0) = 0 := by
  classical
  let x := pointOnLine d c ((n : ℝ) + 1)
  have hx : ¬ InTriangle (n : ℝ) x := by
    intro hi
    have hAxis := (prefixAxis_bounds_of_inside d hi).2
    simp only [x, prefixAxis_pointOnLine] at hAxis
    linarith
  have hPrefix := P.densityAt_eq_signed_fluxPrefix d x
  rw [P.densityAt_eq_zero_of_not_inside hx d] at hPrefix
  have hz : P.fluxPrefix d x = 0 := by
    split_ifs at hPrefix <;> linarith only [hPrefix]
  have hAxis (v : V) : prefixAxis d (P.point v) ≤ (n : ℝ) + 1 :=
    (prefixAxis_bounds_of_inside d (P.inside v)).2.trans (by linarith)
  simpa only [fluxPrefix, Finset.sum_filter, PrefixGate, x, lineCoordinate_pointOnLine,
    prefixAxis_pointOnLine, hAxis, and_true] using hz

/-- If directional flux vanishes away from lattice points, every positive
outward ray starts at a lattice point. Flux and ray densities on an
entire line agree, and ray densities on that line are nonnegative. -/
theorem ray_eq_zero_off_lattice_of_flux (P : PlanarPresentation n V E)
    (hFlux : ∀ v, ¬ IsLatticePoint (P.point v) → ∀ d, P.flux d v = 0)
    {v : V} (hv : ¬ IsLatticePoint (P.point v)) (d : EdgeOrientation) : P.ray d v = 0 := by
  classical
  by_contra hr
  let c := lineCoordinate d (P.point v)
  have hLine : ¬ ∃ a : ℕ, (a : ℝ) = c :=
    fun ⟨a, ha⟩ ↦ hv (P.latticePoint_of_anchored_ray_nat_line hr ha)
  have hOff (w : V) (hw : c = lineCoordinate d (P.point w)) : ¬ IsLatticePoint (P.point w) := by
    intro hwGrid
    obtain ⟨a, ha⟩ := nat_lineCoordinate_of_latticePoint d (P.inside w) hwGrid
    exact hLine ⟨a, ha.trans hw.symm⟩
  have hEq (w : V) :
      (if c = lineCoordinate d (P.point w) then P.flux d w - P.ray d w else 0) =
        -(if c = lineCoordinate d (P.point w) then P.ray d w else 0) := by
    split_ifs with hw
    · rw [hFlux w (hOff w hw) d, zero_sub]
    · rw [neg_zero]
  have hSum : -(∑ w, if c = lineCoordinate d (P.point w) then P.ray d w else 0) = 0 := by
    rw [← Finset.sum_neg_distrib]
    exact (Finset.sum_congr rfl (fun w _ ↦ (hEq w).symm)).trans
      (P.sum_bounded_flux_on_line_eq_zero d c)
  have hLe := Finset.single_le_sum
    (f := fun w : V ↦ if c = lineCoordinate d (P.point w) then P.ray d w else 0)
    (fun w _ ↦ by split_ifs <;> simp [P.ray_nonneg]) (Finset.mem_univ v)
  have hReading : P.ray d v ≤ ∑ w, if c = lineCoordinate d (P.point w) then P.ray d w else 0 := by
    simpa only [show c = lineCoordinate d (P.point v) from rfl, ite_true] using hLe
  exact hr (le_antisymm (by linarith only [hSum, hReading]) (P.ray_nonneg d v))

end QtSelection.LR.Hive.Measure.PlanarPresentation
