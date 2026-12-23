import QtSelection.LR.Hive.Measure.Planar.IntegerSegments

/-!
# Reading a planar presentation on the native lattice

At a lattice vertex the flux of a subdivided segment vanishes unless the
vertex is one of its two endpoints. The remaining flux contributions
group by planar nodes, even when distinct nodes occupy the same point.
-/

namespace QtSelection.LR.Hive.Measure
open Saturation

/-- Read the raw unit edge density in the indicated grid direction. -/
def edgeArray (D : LatticeDensities ℝ) : EdgeOrientation → ℕ → ℕ → ℝ
  | .vertical => D.vertical
  | .horizontal => D.horizontal
  | .diagonal => D.diagonal

namespace PlanarPresentation

variable {n : ℕ} {V E : Type*} [Fintype E] [Fintype V]

private noncomputable def castPoint (j i : ℕ) : ℝ × ℝ := ((j : ℝ), (i : ℝ))

/-- Sample each bounded edge and exterior ray of the native lattice. -/
noncomputable def sample (P : PlanarPresentation n V E) : LatticeDensities ℝ where
  vertical j i := P.densityAt .vertical (castPoint j i)
  horizontal j i := P.densityAt .horizontal (castPoint j i)
  diagonal j i := P.densityAt .diagonal (castPoint j i)
  leftExit k := P.exitAt .diagonal (k : ℝ)
  rightExit k := P.exitAt .vertical (k : ℝ)
  diagonalExit k := P.exitAt .horizontal (k : ℝ)

theorem sample_edgeArray (P : PlanarPresentation n V E) (d : EdgeOrientation) (j i : ℕ) :
    edgeArray P.sample d j i = P.densityAt d (integerPoint (j, i)) := by cases d <;> rfl

theorem sample_exitArray (P : PlanarPresentation n V E) (d : EdgeOrientation) (k : ℕ) :
    exitArray P.sample d k = P.exitAt d (k : ℝ) := by cases d <;> rfl

private theorem exitAt_eq_zero_after (P : PlanarPresentation n V E) (d : EdgeOrientation)
    {k : ℕ} (hk : n < k) : P.exitAt d (k : ℝ) = 0 := by
  classical
  unfold exitAt
  apply Finset.sum_eq_zero
  intro v _
  apply ite_eq_right
  intro h
  have hle : rayCoordinate d (P.point v) ≤ (n : ℝ) := by
    have hi := P.inside v
    cases d
    · exact hi.2.1.trans hi.2.2
    · exact hi.2.1.trans hi.2.2
    · exact hi.2.2
  rw [h] at hle
  exact (not_le_of_gt hk) (by exact_mod_cast hle)

private theorem exitAt_horizontal_zero (P : PlanarPresentation n V E) :
    P.exitAt .horizontal ((0 : ℕ) : ℝ) = 0 := by
  classical
  unfold exitAt
  apply Finset.sum_eq_zero
  intro v _
  split_ifs with h
  · exact P.diagonal_origin v (by simpa [rayCoordinate] using h)
  · rfl

private def onExitSide (n : ℕ) : EdgeOrientation → ℕ → ℕ → Prop
  | .vertical, _, i => i = n
  | .horizontal, j, i => j = i
  | .diagonal, j, _ => j = 0

private instance (n : ℕ) (d : EdgeOrientation) (j i : ℕ) : Decidable (onExitSide n d j i) := by
  cases d <;> exact inferInstanceAs (Decidable (_ = _ : Prop))

private def exitIndex : EdgeOrientation → ℕ → ℕ → ℕ
  | .vertical, j, _ => j
  | .horizontal, _, i => i
  | .diagonal, _, i => i

omit [Fintype V] in
private theorem rayPoint_iff (P : PlanarPresentation n V E)
    (d : EdgeOrientation) (v : V) (j i : ℕ) (hv : P.ray d v ≠ 0) :
    onExitSide n d j i ∧ rayCoordinate d (P.point v) = (exitIndex d j i : ℝ) ↔
      P.point v = castPoint j i := by
  rw [Prod.ext_iff]
  cases d with
  | vertical =>
    simp only [onExitSide, rayCoordinate, exitIndex, castPoint, P.right_anchor v hv,
      Nat.cast_inj]
    tauto
  | horizontal =>
    simp only [onExitSide, rayCoordinate, exitIndex, castPoint, P.diagonal_anchor v hv]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨h, h⟩
    · rintro ⟨hj, hi⟩
      exact ⟨Nat.cast_injective (hj.symm.trans hi), hi⟩
  | diagonal =>
    simp [onExitSide, rayCoordinate, exitIndex, castPoint, P.left_anchor v hv, eq_comm]

private theorem rayFlux_eq (P : PlanarPresentation n V E) (d : EdgeOrientation) (j i : ℕ) :
    (if onExitSide n d j i then P.exitAt d (exitIndex d j i : ℝ) else 0) =
      open Classical in ∑ v, if P.point v = castPoint j i then P.ray d v else 0 := by
  classical
  by_cases hs : onExitSide n d j i
  · simp only [hs, ite_true, exitAt]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : P.ray d v = 0
    · simp [hv]
    · have he := P.rayPoint_iff d v j i hv
      simp only [hs, true_and] at he
      simp only [he]
  · simp only [hs, ite_false]
    symm
    apply Finset.sum_eq_zero
    intro v _
    split_ifs with hv
    · by_contra h
      exact hs ((P.rayPoint_iff d v j i h).mpr hv).1
    · rfl

private theorem endpoint_sum (P : PlanarPresentation n V E) (site : E → V)
    (d : EdgeOrientation) (x : ℝ × ℝ) :
    (open Classical in ∑ v, if P.point v = x then
      (∑ e, if P.direction e = d ∧ site e = v then P.weight e else 0) else 0) =
    (open Classical in ∑ e,
      if P.direction e = d ∧ P.point (site e) = x then P.weight e else 0) := by
  classical
  calc
    _ = ∑ v, ∑ e, if site e = v then
        (if P.direction e = d ∧ P.point v = x then P.weight e else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : P.point v = x
      · simp only [hv, ite_true, and_true]
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : site e = v <;> simp [he]
      · simp [hv]
    _ = _ := by rw [Finset.sum_comm]; simp

private theorem sum_flux (P : PlanarPresentation n V E) (d : EdgeOrientation)
    (x : ℝ × ℝ) :
    (open Classical in ∑ v, if P.point v = x then P.flux d v else 0) =
    (open Classical in
      (∑ v, if P.point v = x then P.ray d v else 0) +
      (∑ e, if P.direction e = d ∧ P.point (P.source e) = x then P.weight e else 0) -
      (∑ e, if P.direction e = d ∧ P.point (P.target e) = x then P.weight e else 0)) := by
  classical
  rw [← P.endpoint_sum P.source d x, ← P.endpoint_sum P.target d x,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : P.point v = x <;> simp [hv, flux]

/-- In each direction, the preceding lattice point indexed for the flux. -/
private def predecessor (d : EdgeOrientation) (j i : ℕ) : Option (ℕ × ℕ) :=
  match d with
  | .vertical => if 0 < i then some (j, i - 1) else none
  | .horizontal => if 0 < j then some (j - 1, i) else none
  | .diagonal => if 0 < j then some (j - 1, i - 1) else none

private noncomputable def alongFlux (d : EdgeOrientation) (current prev : ℝ) : ℝ :=
  match d with
  | .vertical | .horizontal => current - prev
  | .diagonal => prev - current

private noncomputable def latticeFlux (D : LatticeDensities ℝ) (n : ℕ) :
    EdgeOrientation → ℕ → ℕ → ℝ
  | .vertical => D.flux₁ n
  | .horizontal => D.flux₂
  | .diagonal => D.flux₃

private def atPair (f : ℕ → ℕ → ℝ) (p : ℕ × ℕ) : ℝ := f p.1 p.2

private theorem predecessor_if {c : Prop} [Decidable c] (p : ℕ × ℕ) (f : ℕ → ℕ → ℝ) :
    (if c then some p else none).elim 0 (atPair f) =
      if c then f p.1 p.2 else 0 := by
  split_ifs <;> rfl

private theorem latticeFlux_sample (P : PlanarPresentation n V E)
    (d : EdgeOrientation) (j i : ℕ) :
    latticeFlux P.sample n d j i =
      alongFlux d (P.densityAt d (castPoint j i))
        ((predecessor d j i).elim 0 (atPair fun k l ↦ P.densityAt d (castPoint k l))) +
      (if onExitSide n d j i then P.exitAt d (exitIndex d j i : ℝ) else 0) := by
  cases d <;> simp [latticeFlux, LatticeDensities.flux₁, LatticeDensities.flux₂,
    LatticeDensities.flux₃, sample, alongFlux, onExitSide, exitIndex, predecessor, predecessor_if] <;>
    split_ifs <;> simp_all <;> abel

private noncomputable def edgeSample (P : PlanarPresentation n V E) (q : V → ℕ × ℕ)
    (d : EdgeOrientation) (e : E) (j i : ℕ) : ℝ :=
  if P.direction e = d then
    integerSegmentDensity d (q (P.source e)) (q (P.target e)) j i (P.weight e)
  else 0

omit [Fintype V] in
private theorem densityAt_castPoint (P : PlanarPresentation n V E) {q : V → ℕ × ℕ}
    (hGrid : ∀ v, P.point v = integerPoint (q v)) (d : EdgeOrientation) (j i : ℕ) :
    P.densityAt d (castPoint j i) = ∑ e, P.edgeSample q d e j i := by
  classical
  unfold densityAt
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : P.direction e = d
  · simp only [edgeSample, integerSegmentDensity, he, hGrid, integerPoint, castPoint,
      true_and, ite_true]
    split_ifs <;> simp_all
  · simp [edgeSample, he]

private theorem castPoint_injective_pairs (j i : ℕ) (p : ℕ × ℕ) :
    integerPoint p = castPoint j i ↔ (j, i) = p := by
  simp [integerPoint, castPoint, Prod.ext_iff, eq_comm]

omit [Fintype V] in
private theorem edgeSample_derivative (P : PlanarPresentation n V E) {q : V → ℕ × ℕ}
    (hGrid : ∀ v, P.point v = integerPoint (q v)) (d : EdgeOrientation) (e : E)
    (j i : ℕ) (hji : j ≤ i) :
    open Classical in
    alongFlux d (P.edgeSample q d e j i)
        ((predecessor d j i).elim 0 (atPair (P.edgeSample q d e))) =
      (if P.direction e = d ∧ P.point (P.source e) = castPoint j i then P.weight e else 0) -
      (if P.direction e = d ∧ P.point (P.target e) = castPoint j i then P.weight e else 0) := by
  classical
  by_cases he : P.direction e = d
  · have ha := P.aligned e
    rw [he, hGrid, hGrid] at ha
    simp only [edgeSample, he, ite_true, true_and, hGrid, castPoint_injective_pairs]
    cases d with
    | vertical =>
      simpa [alongFlux, predecessor, predecessor_if, edgeSample, he] using
        integerSegmentDensity_vertical_derivative ha j i (P.weight e)
    | horizontal =>
      simpa [alongFlux, predecessor, predecessor_if, edgeSample, he] using
        integerSegmentDensity_horizontal_derivative ha j i (P.weight e)
    | diagonal =>
      simpa [alongFlux, predecessor, predecessor_if, edgeSample, he] using
        integerSegmentDensity_diagonal_derivative ha j i hji (P.weight e)
  · cases d <;> simp [alongFlux, predecessor, predecessor_if, edgeSample, he]

omit [Fintype V] in
private theorem predecessor_sum (P : PlanarPresentation n V E) {q : V → ℕ × ℕ}
    (hGrid : ∀ v, P.point v = integerPoint (q v)) (d : EdgeOrientation) (j i : ℕ) :
    (predecessor d j i).elim 0 (atPair fun k l ↦ P.densityAt d (castPoint k l)) =
      ∑ e, (predecessor d j i).elim 0 (atPair (P.edgeSample q d e)) := by
  cases h : predecessor d j i with
  | none => simp
  | some p => exact P.densityAt_castPoint hGrid d p.1 p.2

private theorem sample_latticeFlux_eq (P : PlanarPresentation n V E) {q : V → ℕ × ℕ}
    (hGrid : ∀ v, P.point v = integerPoint (q v))
    (d : EdgeOrientation) (j i : ℕ) (hji : j ≤ i) :
    latticeFlux P.sample n d j i =
      (open Classical in ∑ v, if P.point v = castPoint j i then P.flux d v else 0) := by
  classical
  rw [P.latticeFlux_sample, P.rayFlux_eq, P.densityAt_castPoint hGrid,
    P.predecessor_sum hGrid, P.sum_flux]
  have hdistrib :
      alongFlux d (∑ e, P.edgeSample q d e j i)
          (∑ e, (predecessor d j i).elim 0 (atPair (P.edgeSample q d e))) =
        ∑ e, alongFlux d (P.edgeSample q d e j i)
          ((predecessor d j i).elim 0 (atPair (P.edgeSample q d e))) := by
    cases d <;> simp [alongFlux, Finset.sum_sub_distrib]
  rw [hdistrib]
  simp_rw [P.edgeSample_derivative hGrid d _ j i hji, Finset.sum_sub_distrib]
  abel

private theorem sample_balanced (P : PlanarPresentation n V E) {q : V → ℕ × ℕ}
    (hGrid : ∀ v, P.point v = integerPoint (q v)) (hBal : P.Balanced) :
    P.sample.Balanced n := by
  classical
  intro j i hji _
  change latticeFlux P.sample n .vertical j i = latticeFlux P.sample n .horizontal j i ∧
    latticeFlux P.sample n .horizontal j i = latticeFlux P.sample n .diagonal j i
  simp_rw [P.sample_latticeFlux_eq hGrid _ j i hji]
  exact ⟨Finset.sum_congr rfl (fun v _ ↦ by rw [(hBal v).1]),
    Finset.sum_congr rfl (fun v _ ↦ by rw [(hBal v).2])⟩

private theorem sample_nonnegative (P : PlanarPresentation n V E) :
    ∀ idx : DensityIndex n, 0 ≤ P.sample.atIndex idx := by
  rintro (⟨j, i, _, _⟩ | ⟨j, i, _, _⟩ | ⟨j, i, _, _⟩ |
    ⟨i, _⟩ | ⟨i, _⟩ | ⟨i, _⟩)
  · exact P.densityAt_nonnegative .vertical (castPoint j i)
  · exact P.densityAt_nonnegative .horizontal (castPoint j i)
  · exact P.densityAt_nonnegative .diagonal (castPoint j i)
  · exact P.exitAt_nonnegative .diagonal i
  · exact P.exitAt_nonnegative .vertical i
  · exact P.exitAt_nonnegative .horizontal i

private theorem sample_supported (P : PlanarPresentation n V E) {q : V → ℕ × ℕ}
    (hGrid : ∀ v, P.point v = integerPoint (q v)) : P.sample.Supported n := by
  classical
  have hInterior (d : EdgeOrientation) (j i : ℕ)
      (hNone : ¬ match d with
        | .vertical | .diagonal => j ≤ i ∧ i < n
        | .horizontal => j < i ∧ i ≤ n) :
      P.densityAt d (castPoint j i) = 0 := by
    unfold densityAt
    apply Finset.sum_eq_zero
    intro e _
    apply ite_eq_right
    rintro ⟨he, hx⟩
    have ha := P.aligned e
    have hp := P.inside (P.source e)
    have hq := P.inside (P.target e)
    rw [he, hGrid, hGrid] at ha
    rw [hGrid] at hp hq
    rw [hGrid, hGrid] at hx
    cases d with
    | vertical => exact hNone (onSegment_vertical_integer_supported ha hp hq hx)
    | horizontal => exact hNone (onSegment_horizontal_integer_supported ha hp hq hx)
    | diagonal => exact hNone (onSegment_diagonal_integer_supported ha hp hq hx)
  exact ⟨hInterior .vertical, hInterior .horizontal, hInterior .diagonal,
    fun _ h ↦ P.exitAt_eq_zero_after .diagonal h,
    fun _ h ↦ P.exitAt_eq_zero_after .vertical h,
    fun _ h ↦ P.exitAt_eq_zero_after .horizontal h, P.exitAt_horizontal_zero⟩

/-- An integral placement of a balanced planar presentation gives a positive
native lattice measure with the same edge and exit samples. -/
noncomputable def toLatticeMeasure (P : PlanarPresentation n V E) {q : V → ℕ × ℕ}
    (hGrid : ∀ v, P.point v = integerPoint (q v)) (hBal : P.Balanced) :
    PositiveLatticeMeasure n :=
  ⟨P.sample, P.sample_supported hGrid, P.sample_balanced hGrid hBal, P.sample_nonnegative⟩

end PlanarPresentation

end QtSelection.LR.Hive.Measure
