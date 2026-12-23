import QtSelection.LR.Hive.Measure.Planar.HiveRigidity

/-!
# The support of planar submeasures of a lattice measure

Positive segments lie on integral supporting lines, and positive rays
start at lattice points. Every nonlattice node has zero flux in each
direction, even when the presentation subdivides a segment there.
-/

namespace QtSelection.LR.Hive.Measure.PlanarPresentation

open Saturation

variable {n : ℕ} {V E : Type*} [Fintype V] [Fintype E]

/-- Domination of bounded-segment and exit-ray densities. -/
def DominatedBy (P : PlanarPresentation n V E) (m : PositiveLatticeMeasure n) : Prop :=
  (∀ d x, P.densityAt d x ≤ (latticePresentation m).densityAt d x) ∧
  ∀ d x, P.exitAt d x ≤ (latticePresentation m).exitAt d x

/-- A point with nonnegative integer chart coordinates. -/
def IsLatticePoint (x : ℝ × ℝ) : Prop := ∃ q : ℕ × ℕ, x = integerPoint q

omit [Fintype V] in
theorem latticePresentation_integral_line_of_pos_density (m : PositiveLatticeMeasure n)
    {d : EdgeOrientation} {x : ℝ × ℝ} (h : 0 < (latticePresentation m).densityAt d x) :
    ∃ z : ℤ, (z : ℝ) = lineCoordinate d x := by
  let Q := latticePresentation m
  obtain ⟨e, _, he⟩ := Q.exists_segment_of_densityAt_pos h
  let q := Q.source e
  have hLine : lineCoordinate d x = lineCoordinate d (LatticePresentation.point q) := he.1
  cases d with
  | vertical => exact ⟨q.val.1.val, by simpa [LatticePresentation.point, lineCoordinate] using hLine.symm⟩
  | horizontal => exact ⟨q.val.2.val, by simpa [LatticePresentation.point, lineCoordinate] using hLine.symm⟩
  | diagonal =>
    refine ⟨(q.val.2.val : ℤ) - q.val.1.val, ?_⟩
    simpa [LatticePresentation.point, lineCoordinate] using hLine.symm

omit [Fintype V] in
private theorem exists_point_on_aligned_segment {d : EdgeOrientation} {p q : ℝ × ℝ}
    (h : OrientedSegment d p q) : ∃ x, OnSegment d p q x := by
  cases d with
  | vertical => exact ⟨p, rfl, le_rfl, h.2⟩
  | horizontal => exact ⟨p, rfl, le_rfl, h.2⟩
  | diagonal => exact ⟨q, h.1.symm, le_rfl, h.2⟩

private theorem DominatedBy.integerLine_of_pos_segment {P : PlanarPresentation n V E}
    {m : PositiveLatticeMeasure n} (h : P.DominatedBy m) {e : E} (hPos : P.weight e ≠ 0) :
    ∃ z : ℤ, (z : ℝ) = lineCoordinate (P.direction e) (P.point (P.source e)) := by
  obtain ⟨x, hx⟩ := exists_point_on_aligned_segment (P.aligned e)
  obtain ⟨z, hz⟩ := latticePresentation_integral_line_of_pos_density m
    ((P.densityAt_pos_of_segment e x hx hPos).trans_le (h.1 (P.direction e) x))
  exact ⟨z, hz.trans hx.1⟩

private theorem DominatedBy.latticePoint_of_pos_ray {P : PlanarPresentation n V E}
    {m : PositiveLatticeMeasure n} (h : P.DominatedBy m) {d : EdgeOrientation} {v : V}
    (hRay : P.ray d v ≠ 0) : IsLatticePoint (P.point v) := by
  have hReading := (P.exitAt_pos_of_ray_ne_zero hRay).trans_le (h.2 d (rayCoordinate d (P.point v)))
  rw [latticePresentation_hasExits m] at hReading
  have hIndex : ∃ k : Fin (n + 1), (k.val : ℝ) = rayCoordinate d (P.point v) := by
    by_contra! hNo
    simp [extendExit, hNo] at hReading
  obtain ⟨k, hk⟩ := hIndex
  cases d with
  | vertical => exact ⟨(k.val, n), Prod.ext hk.symm (P.right_anchor v hRay)⟩
  | horizontal => exact ⟨(k.val, k.val), Prod.ext hk.symm ((P.diagonal_anchor v hRay).symm.trans hk.symm)⟩
  | diagonal => exact ⟨(0, k.val), Prod.ext (by simpa [integerPoint] using P.left_anchor v hRay) hk.symm⟩

theorem DominatedBy.ray_eq_zero_of_not_latticePoint {P : PlanarPresentation n V E}
    {m : PositiveLatticeMeasure n} (h : P.DominatedBy m) {v : V} (hv : ¬ IsLatticePoint (P.point v))
    (d : EdgeOrientation) : P.ray d v = 0 :=
  by_contra fun hRay ↦ hv (h.latticePoint_of_pos_ray hRay)

private theorem DominatedBy.integerLine_of_incident {P : PlanarPresentation n V E}
    {m : PositiveLatticeMeasure n} (h : P.DominatedBy m) {v : V} {d : EdgeOrientation}
    (hv : P.IncidentDirection v d) : ∃ z : ℤ, (z : ℝ) = lineCoordinate d (P.point v) := by
  rcases hv with hRay | ⟨e, he, hd, hs | ht⟩
  · obtain ⟨⟨j, i⟩, hv⟩ := h.latticePoint_of_pos_ray hRay
    rw [hv]
    cases d with
    | vertical => exact ⟨j, by simp [lineCoordinate, integerPoint]⟩
    | horizontal => exact ⟨i, by simp [lineCoordinate, integerPoint]⟩
    | diagonal => exact ⟨(i : ℤ) - j, by simp [lineCoordinate, integerPoint]⟩
  · obtain ⟨z, hz⟩ := h.integerLine_of_pos_segment he
    exact ⟨z, by rwa [hd, hs] at hz⟩
  · obtain ⟨z, hz⟩ := h.integerLine_of_pos_segment he
    exact ⟨z, by rwa [(P.aligned e).1, hd, ht] at hz⟩

omit [Fintype V] in
theorem incidentDirection_of_flux_ne_zero (P : PlanarPresentation n V E)
    {v : V} {d : EdgeOrientation} (hFlux : P.flux d v ≠ 0) : P.IncidentDirection v d := by
  classical
  by_contra h
  have hRay : P.ray d v = 0 := by_contra fun hr ↦ h (Or.inl hr)
  have hEdge (e : E) (hDirection : P.direction e = d) (hEnd : P.source e = v ∨ P.target e = v) :
      P.weight e = 0 := by_contra fun hw ↦ h (Or.inr ⟨e, hw, hDirection, hEnd⟩)
  have hSum (site : E → V) (hEnd : ∀ e, site e = v → P.source e = v ∨ P.target e = v) :
      (∑ e, if P.direction e = d ∧ site e = v then P.weight e else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    split_ifs with hSome
    · exact hEdge e hSome.1 (hEnd e hSome.2)
    · rfl
  exact hFlux (by simp [flux, hRay, hSum P.source (fun _ h' ↦ Or.inl h'),
    hSum P.target (fun _ h' ↦ Or.inr h')])

/-- Arbitrary off-lattice subdivisions in a planar submeasure add no flux. -/
theorem DominatedBy.flux_eq_zero_of_not_latticePoint {P : PlanarPresentation n V E}
    {m : PositiveLatticeMeasure n} (h : P.DominatedBy m) (hBal : P.Balanced)
    {v : V} (hv : ¬ IsLatticePoint (P.point v)) (d : EdgeOrientation) : P.flux d v = 0 := by
  by_contra hFlux
  have hEqual (e : EdgeOrientation) : P.flux e v = P.flux d v := by
    have hV := (hBal v).1
    have hH := (hBal v).2
    cases e <;> cases d <;> simp only [hV, hH]
  obtain ⟨j, hj⟩ := h.integerLine_of_incident
    (P.incidentDirection_of_flux_ne_zero (fun hZero ↦ hFlux ((hEqual .vertical).symm.trans hZero)))
  obtain ⟨i, hi⟩ := h.integerLine_of_incident
    (P.incidentDirection_of_flux_ne_zero (fun hZero ↦ hFlux ((hEqual .horizontal).symm.trans hZero)))
  change (j : ℝ) = (P.point v).1 at hj
  change (i : ℝ) = (P.point v).2 at hi
  have hJ : 0 ≤ j := by exact_mod_cast (hj.symm ▸ (P.inside v).1)
  have hI : 0 ≤ i := by exact_mod_cast (hi.symm ▸ ((P.inside v).1.trans (P.inside v).2.1))
  apply hv
  refine ⟨(j.toNat, i.toNat), Prod.ext ?_ ?_⟩
  · change (P.point v).1 = (j.toNat : ℝ)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hJ, hj]
  · change (P.point v).2 = (i.toNat : ℝ)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hI, hi]

theorem sample_atIndex_nonnegative (P : PlanarPresentation n V E) (i : DensityIndex n) :
    0 ≤ P.sample.atIndex i := by
  cases i <;> first | apply P.densityAt_nonnegative | apply P.exitAt_nonnegative

private theorem DominatedBy.sample_edgeArray_le {P : PlanarPresentation n V E}
    {m : PositiveLatticeMeasure n} (h : P.DominatedBy m) (d : EdgeOrientation) (j i : ℕ) :
    edgeArray P.sample d j i ≤ edgeArray m.val d j i := by
  rw [P.sample_edgeArray]
  have he := h.1 d (integerPoint (j, i))
  rw [show integerPoint (j, i) = ((j : ℝ), (i : ℝ)) from rfl, latticePresentation_densityAt] at he
  cases d <;> exact he

private theorem DominatedBy.sample_exitArray_le {P : PlanarPresentation n V E}
    {m : PositiveLatticeMeasure n} (h : P.DominatedBy m) (d : EdgeOrientation) (i : ℕ) :
    exitArray P.sample d i ≤ exitArray m.val d i := by
  rw [P.sample_exitArray, ← sample_latticePresentation m]
  rw [sample_exitArray]
  exact h.2 d i

theorem DominatedBy.sample_atIndex_le {P : PlanarPresentation n V E}
    {m : PositiveLatticeMeasure n} (h : P.DominatedBy m) (i : DensityIndex n) :
    P.sample.atIndex i ≤ m.val.atIndex i := by
  cases i
  · exact h.sample_edgeArray_le .vertical _ _
  · exact h.sample_edgeArray_le .horizontal _ _
  · exact h.sample_edgeArray_le .diagonal _ _
  · exact h.sample_exitArray_le .diagonal _
  · exact h.sample_exitArray_le .vertical _
  · exact h.sample_exitArray_le .horizontal _

/-- The integer samples vanish at inadmissible bounded edges and exits. -/
theorem DominatedBy.sample_supported {P : PlanarPresentation n V E}
    {m : PositiveLatticeMeasure n} (h : P.DominatedBy m) : P.sample.Supported n := by
  have hEdge (d : EdgeOrientation) (j i : ℕ) (hz : edgeArray m.val d j i = 0) :
      edgeArray P.sample d j i = 0 := by
    apply le_antisymm ((h.sample_edgeArray_le d j i).trans_eq hz)
    rw [P.sample_edgeArray]
    exact P.densityAt_nonnegative d _
  have hRay (d : EdgeOrientation) (i : ℕ) (hz : exitArray m.val d i = 0) :
      exitArray P.sample d i = 0 := by
    apply le_antisymm ((h.sample_exitArray_le d i).trans_eq hz)
    rw [P.sample_exitArray]
    exact P.exitAt_nonnegative d _
  exact ⟨fun j i hi ↦ hEdge .vertical j i (m.property.1.vertical_zero j i hi),
    fun j i hi ↦ hEdge .horizontal j i (m.property.1.horizontal_zero j i hi),
    fun j i hi ↦ hEdge .diagonal j i (m.property.1.diagonal_zero j i hi),
    fun i hi ↦ hRay .diagonal i (m.property.1.leftExit_zero i hi),
    fun i hi ↦ hRay .vertical i (m.property.1.rightExit_zero i hi),
    fun i hi ↦ hRay .horizontal i (m.property.1.diagonalExit_zero i hi),
    hRay .horizontal 0 m.property.1.diagonalExit_origin⟩

end QtSelection.LR.Hive.Measure.PlanarPresentation
