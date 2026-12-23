import QtSelection.LR.Hive.Measure.Dual.GridBoundary

/-!
# Coordinates and lengths of the reflected dual grid

A primal edge produces a dual segment with unit density and length
equal to the primal edge density. Interior and boundary edges satisfy
the same displacement equation in the reflected chart.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone

variable {n : ℕ}

/-- The three native positive oriented grid vectors in chart coordinates. -/
def nativeDirectionVector : EdgeOrientation → ℝ × ℝ
  | .vertical => (0, 1)
  | .horizontal => (1, 0)
  | .diagonal => (-1, -1)

/-- The chart positions after deflating and reflecting every dual node. -/
def reflectedDualPoint (f : Vertex n → ℝ) : DualNode n → ℝ × ℝ
  | .inl t => reflectChart (outputPart f 1) (dualPoint f t)
  | .inr a => reflectChart (outputPart f 1) (dualBoundaryPoint f a.val.orientation (boundaryGridIndex a))

/-- The primal density, interpreted as the new edge length. -/
def dualEdgeLength (f : Vertex n → ℝ) (e : GridEdge n) : ℝ :=
  if h : e.dualRhombus = none then boundaryEdgeDensity f e.orientation (boundaryGridIndex ⟨e, h⟩)
  else rhombusSlack (e.dualRhombus.get (Option.isSome_iff_ne_none.mpr h)) f

theorem dualEdgeLength_of_interior (f : Vertex n → ℝ) {e : GridEdge n} {r : RhombusIndex n}
    (h : e.dualRhombus = some r) :
    dualEdgeLength f e = rhombusSlack r f := by
  unfold dualEdgeLength
  split
  · next hn => simp [h] at hn
  · rw [Option.get_of_eq_some _ h]

theorem dualEdgeLength_of_boundary (f : Vertex n → ℝ) (a : BoundaryGridEdge n) :
    dualEdgeLength f a.val = boundaryEdgeDensity f a.val.orientation (boundaryGridIndex a) := by
  unfold dualEdgeLength
  rw [dite_eq_left a.property]

theorem dualEdgeLength_nonneg {f : Vertex n → ℝ} (hf : f ∈ positiveHiveLabels n)
    (e : GridEdge n) : 0 ≤ dualEdgeLength f e := by
  cases h : e.dualRhombus with
  | some r =>
    rw [dualEdgeLength_of_interior f h]
    exact (rhombusConcave_iff_nonneg_rhombusSlack f).mp
      (mem_positiveHiveLabels_iff.mp hf).2.1 r
  | none =>
    rw [dualEdgeLength_of_boundary f (⟨e, h⟩ : BoundaryGridEdge n)]
    let k := boundaryGridIndex (⟨e, h⟩ : BoundaryGridEdge n)
    have hk := k.isLt
    change 0 ≤ boundaryEdgeDensity f e.orientation k
    cases e.orientation with
    | vertical => exact density_nonnegative hf (.vertical 0 k.val (Nat.zero_le _) hk)
    | horizontal => exact density_nonnegative hf (.horizontal k.val n hk le_rfl)
    | diagonal => exact density_nonnegative hf (.diagonal k.val k.val le_rfl hk)

private theorem reflectChart_sub (s : ℝ) (p q v : ℝ × ℝ) (a : ℝ)
    (h : q - p = a • v) :
    reflectChart s q - reflectChart s p = a • (-v.2, -v.1) := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
  apply Prod.ext
  · simp only [reflectChart, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    linarith
  · simp only [reflectChart, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
    linarith

private theorem reflectedBoundary_displacement (f : Vertex n → ℝ)
    (d : EdgeOrientation) (k : Fin n) :
    reflectedDualPoint f (.inr (boundaryGridEdge d k)) -
      reflectedDualPoint f (.inl (.inl (triangleAtBoundaryEdge d k))) =
      boundaryEdgeDensity f d k • nativeDirectionVector (reflectedDirection d) := by
  have h := dualBoundaryPoint_eq f d k
  have hSub : dualBoundaryPoint f d k - dualPoint f (.inl (triangleAtBoundaryEdge d k)) =
      boundaryEdgeDensity f d k • dualBoundaryVector d := by
    rw [h]
    abel
  have hRefl := reflectChart_sub (outputPart f 1) _ _ _ _ hSub
  simp only [reflectedDualPoint, boundaryGridEdge_orientation, boundaryGridIndex_boundaryGridEdge]
  cases d <;> simpa [dualBoundaryVector, nativeDirectionVector, reflectedDirection] using hRefl

private theorem reflectedInterior_displacement (f : Vertex n → ℝ) (r : RhombusIndex n) :
    reflectedDualPoint f (.inl (rhombusTriangles r).2) -
      reflectedDualPoint f (.inl (rhombusTriangles r).1) =
      rhombusSlack r f • nativeDirectionVector (reflectedDirection (GridEdge.ofRhombus r).orientation) := by
  have h := dualPoint_sub_eq_slack f r
  rw [sharedSideVector_eq] at h
  have hj := congrArg Prod.fst h
  have hi := congrArg Prod.snd h
  rcases r with (_ | (_ | _)) <;>
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      rhombusSideTriangles, Prod.swap, rotateClockwise60] at hj hi <;>
    apply Prod.ext
  all_goals
    simp only [reflectedDualPoint, reflectChart, GridEdge.ofRhombus, GridEdge.orientation,
      reflectedDirection, nativeDirectionVector, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linarith

/-- Every reflected deflated edge is exactly its primal density times the
new oriented native vector, including edges of length zero. -/
theorem reflectedDualPoint_sub_eq (f : Vertex n → ℝ) (e : GridEdge n) :
    reflectedDualPoint f (dualTarget e) - reflectedDualPoint f (dualSource e) =
      dualEdgeLength f e • nativeDirectionVector (reflectedDirection e.orientation) := by
  cases h : e.dualRhombus with
  | some r =>
    have he := GridEdge.ofRhombus_of_dualRhombus h
    rw [dualTarget_of_interior h, dualEdgeLength_of_interior f h, ← he, dualSource,
      GridEdge.upTriangle_ofRhombus]
    exact reflectedInterior_displacement f r
  | none =>
    let a : BoundaryGridEdge n := ⟨e, h⟩
    rw [dualTarget_of_boundary a, dualEdgeLength_of_boundary f a]
    have hB := reflectedBoundary_displacement f a.val.orientation (boundaryGridIndex a)
    rw [← dualSource_boundaryGridEdge, boundaryGridEdge_index a] at hB
    exact hB

theorem reflectedDualPoint_eq_of_length_zero (f : Vertex n → ℝ) (e : GridEdge n)
    (hZero : dualEdgeLength f e = 0) :
    reflectedDualPoint f (dualTarget e) = reflectedDualPoint f (dualSource e) := by
  have h := reflectedDualPoint_sub_eq f e
  rw [hZero, zero_smul] at h
  exact sub_eq_zero.mp h

theorem reflectedDualPoint_orientedSegment (f : Vertex n → ℝ) (e : GridEdge n)
    (hPos : 0 < dualEdgeLength f e) :
    OrientedSegment (reflectedDirection e.orientation)
      (reflectedDualPoint f (dualSource e)) (reflectedDualPoint f (dualTarget e)) := by
  have h := reflectedDualPoint_sub_eq f e
  have hj := congrArg Prod.fst h
  have hi := congrArg Prod.snd h
  cases hd : reflectedDirection e.orientation <;>
    simp only [OrientedSegment, lineCoordinate, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, hd, nativeDirectionVector] at hj hi ⊢ <;>
    exact ⟨by linarith, by linarith⟩

/-- The reflected boundary ray node lies at its indexed primal row length. -/
theorem reflectedDualPoint_boundary (f : Vertex n → ℝ) (d : EdgeOrientation) (k : Fin n) :
    reflectedDualPoint f (.inr (boundaryGridEdge d k)) =
      match d with
      | .vertical => (leftPart f (k.val + 1), outputPart f 1)
      | .horizontal => (0, rightPart f (k.val + 1))
      | .diagonal => (outputPart f (k.val + 1), outputPart f (k.val + 1)) := by
  cases d <;>
    simpa only [reflectedDualPoint, boundaryGridEdge_orientation, boundaryGridIndex_boundaryGridEdge]
      using reflectChart_dualBoundaryPoint f _ k

/-- All reflected triangle and ray nodes are in the actual dual triangle. -/
theorem reflectedDualPoint_inTriangle {f : Vertex n → ℝ} (hf : f ∈ positiveHiveLabels n)
    (v : DualNode n) : InTriangle (outputPart f 1) (reflectedDualPoint f v) := by
  have hSource (t : UnitTriangle n) : InTriangle (outputPart f 1) (dualPoint f t) := by
    rw [← weight_fromLabels_eq_outputPart f]
    exact dualPoint_inTriangle_of_positive hf t
  rcases v with t | a
  · exact reflectChart_inTriangle (hSource t)
  obtain ⟨⟨d, k⟩, rfl⟩ := (boundaryGridEquiv n).surjective a
  change InTriangle (outputPart f 1) (reflectedDualPoint f (.inr (boundaryGridEdge d k)))
  have hs : InTriangle (outputPart f 1)
      (reflectedDualPoint f (.inl (.inl (triangleAtBoundaryEdge d k)))) :=
    reflectChart_inTriangle (hSource _)
  obtain ⟨hx, hxy, hy⟩ := hs
  have h := reflectedBoundary_displacement f d k
  rw [reflectedDualPoint_boundary] at h ⊢
  have hj := congrArg Prod.fst h
  have hi := congrArg Prod.snd h
  cases d <;>
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      nativeDirectionVector, reflectedDirection] at hj hi <;>
    exact ⟨by linarith, by linarith, by linarith⟩

end QtSelection.LR.Hive.Measure.Inflation
