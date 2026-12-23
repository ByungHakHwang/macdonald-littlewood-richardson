import QtSelection.LR.Hive.Measure.Dual.NodePlanes

/-!
# Contact and incidence for every reflected dual edge

Both end planes of a reflected dual edge contact the two corresponding
primal edge vertices. A third node on the closed dual segment has the
same contact constraints. These constraints are linear and persist under
every direction in the active face of the primal hive.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone

variable {n : ℕ} {f g : Vertex n → ℝ}

/-- The primal endpoints of the unit edge giving rise to a dual segment. -/
def edgeContactVertices (e : GridEdge n) : Vertex n × Vertex n :=
  if h : e.dualRhombus = none then boundaryEdgeVertices e.orientation (boundaryGridIndex ⟨e, h⟩)
  else rhombusSharedVertices (e.dualRhombus.get (Option.isSome_iff_ne_none.mpr h))

theorem edgeContactVertices_of_interior {e : GridEdge n} {r : RhombusIndex n}
    (h : e.dualRhombus = some r) :
    edgeContactVertices e = rhombusSharedVertices r := by
  unfold edgeContactVertices
  split
  · next hn => simp [h] at hn
  · rw [Option.get_of_eq_some _ h]

theorem edgeContactVertices_of_boundary (a : BoundaryGridEdge n) :
    edgeContactVertices a.val = boundaryEdgeVertices a.val.orientation (boundaryGridIndex a) := by
  unfold edgeContactVertices
  rw [dite_eq_left a.property]

private theorem edgeContactVertices_vector (e : GridEdge n) :
    vertexPoint (edgeContactVertices e).2 - vertexPoint (edgeContactVertices e).1 =
      match e.orientation with
      | .vertical => (0, 1)
      | .horizontal => (1, 0)
      | .diagonal => (1, 1) := by
  cases h : e.dualRhombus with
  | some r =>
    have he := GridEdge.ofRhombus_of_dualRhombus h
    rw [edgeContactVertices_of_interior h, ← he]
    change sharedSideVector r = _
    rw [sharedSideVector_eq]
    rcases r with (_ | (_ | _)) <;> rfl
  | none =>
    let a : BoundaryGridEdge n := ⟨e, h⟩
    rw [edgeContactVertices_of_boundary a]
    let k := boundaryGridIndex a
    change vertexPoint (boundaryEdgeVertices e.orientation k).2 -
        vertexPoint (boundaryEdgeVertices e.orientation k).1 = _
    cases e.orientation <;>
      norm_num [boundaryEdgeVertices, vertexPoint, Vertex.chart, Prod.fst_sub, Prod.snd_sub,
        Nat.cast_add]

/-- Every representing node plane gives the line coordinate of its
reflected point by taking the difference on the corresponding primal edge. -/
theorem lineCoordinate_node_eq_edge_difference (f : Vertex n → ℝ)
    (e : GridEdge n) (v : DualNode n) :
    lineCoordinate (reflectedDirection e.orientation) (reflectedDualPoint f v) =
      (dualNodeAffine f v).atVertex (edgeContactVertices e).2 -
        (dualNodeAffine f v).atVertex (edgeContactVertices e).1 := by
  let a := dualNodeAffine f v
  have h :
      a.atVertex (edgeContactVertices e).2 - a.atVertex (edgeContactVertices e).1 =
        a.deltaJ * (vertexPoint (edgeContactVertices e).2 - vertexPoint (edgeContactVertices e).1).1 +
        a.deltaI * (vertexPoint (edgeContactVertices e).2 - vertexPoint (edgeContactVertices e).1).2 := by
    simp only [AffineLabel.atVertex, vertexPoint, Prod.fst_sub, Prod.snd_sub]
    ring
  change _ = a.atVertex (edgeContactVertices e).2 - a.atVertex (edgeContactVertices e).1
  rw [h, edgeContactVertices_vector, reflectedDualPoint_eq_nodeAffine]
  cases e.orientation <;> simp [reflectedDirection, lineCoordinate, a]

/-- The primal edge is in contact with both end planes of its dual segment. -/
theorem dualEdge_endContacts (f : Vertex n → ℝ) (e : GridEdge n) :
    let p := (edgeContactVertices e).1
    let q := (edgeContactVertices e).2
    ((dualNodeAffine f (dualSource e)).atVertex p = f p ∧
      (dualNodeAffine f (dualSource e)).atVertex q = f q) ∧
    ((dualNodeAffine f (dualTarget e)).atVertex p = f p ∧
      (dualNodeAffine f (dualTarget e)).atVertex q = f q) := by
  cases h : e.dualRhombus with
  | some r =>
    have he := GridEdge.ofRhombus_of_dualRhombus h
    dsimp only
    rw [edgeContactVertices_of_interior h, dualTarget_of_interior h, ← he, dualSource,
      GridEdge.upTriangle_ofRhombus]
    exact ⟨⟨triangleAffine_atVertex f _ (sharedVertices_mem_left r).1,
        triangleAffine_atVertex f _ (sharedVertices_mem_left r).2⟩,
      ⟨triangleAffine_atVertex f _ (sharedVertices_mem_right r).1,
        triangleAffine_atVertex f _ (sharedVertices_mem_right r).2⟩⟩
  | none =>
    let a : BoundaryGridEdge n := ⟨e, h⟩
    let d := a.val.orientation
    let k := boundaryGridIndex a
    have hs : dualSource e = .inl (.inl (triangleAtBoundaryEdge d k)) := by
      rw [← dualSource_boundaryGridEdge]
      exact congrArg (fun a : BoundaryGridEdge n ↦ dualSource a.val) (boundaryGridEdge_index a).symm
    dsimp only
    rw [edgeContactVertices_of_boundary a, dualTarget_of_boundary a, hs]
    exact ⟨⟨triangleAffine_atVertex f _ (boundaryEdgeVertices_mem_triangle d k).1,
        triangleAffine_atVertex f _ (boundaryEdgeVertices_mem_triangle d k).2⟩,
      boundaryAffine_eq_at_edgeVertices f d k⟩

/-- A node between the two ends of a dual segment contacts both endpoints
of the corresponding primal edge. The node can itself be a ray node. -/
theorem dualNodeAffine_contacts_of_edge_incidence (hf : f ∈ positiveHiveLabels n)
    (e : GridEdge n) (v : DualNode n) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hSum : α + β = 1)
    (hAt : reflectedDualPoint f v = α • reflectedDualPoint f (dualSource e) +
      β • reflectedDualPoint f (dualTarget e)) :
    (dualNodeAffine f v).atVertex (edgeContactVertices e).1 = f (edgeContactVertices e).1 ∧
      (dualNodeAffine f v).atVertex (edgeContactVertices e).2 = f (edgeContactVertices e).2 := by
  let a := dualNodeAffine f (dualSource e)
  let b := dualNodeAffine f (dualTarget e)
  let c := affineBlend a b α β
  have hc (p : Vertex n) : f p ≤ c.atVertex p := by
    change f p ≤ (affineBlend a b α β).atVertex p
    rw [affineBlend_atVertex]
    calc
      f p = α * f p + β * f p := by rw [← add_mul, hSum, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (label_le_dualNodeAffine hf _ p) hα)
        (mul_le_mul_of_nonneg_left (label_le_dualNodeAffine hf _ p) hβ)
  have hcAt (p : Vertex n) (hpa : a.atVertex p = f p) (hpb : b.atVertex p = f p) :
      c.atVertex p = f p := by
    change (affineBlend a b α β).atVertex p = f p
    rw [affineBlend_atVertex, hpa, hpb, ← add_mul, hSum, one_mul]
  have he := dualEdge_endContacts f e
  have hFirst := hcAt _ he.1.1 he.2.1
  have hLast := hcAt _ he.1.2 he.2.2
  have h₁ := congrArg Prod.fst hAt
  have h₂ := congrArg Prod.snd hAt
  simp only [reflectedDualPoint_eq_nodeAffine, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at h₁ h₂
  have hI : (dualNodeAffine f v).deltaI = c.deltaI := h₁
  have hJ : (dualNodeAffine f v).deltaJ = c.deltaJ := by
    change (dualNodeAffine f v).deltaJ = α * a.deltaJ + β * b.deltaJ
    dsimp [a, b]
    linear_combination h₂ - h₁
  obtain ⟨p, hp⟩ := dualNodeAffine_exists_contact f v
  have heq := supportedAffine_eq_of_same_gradient (dualNodeAffine f v) c hJ hI
    (label_le_dualNodeAffine hf v) hc p (edgeContactVertices e).1 hp hFirst
  rw [heq]
  exact ⟨hFirst, hLast⟩

/-- Every vertex-on-segment incidence forces a line equality on the
entire active kernel, for interior and boundary dual edges and nodes. -/
theorem reflectedDual_line_eq_of_edge_incidence
    (hf : f ∈ positiveHiveLabels n) (hg : g ∈ activeKernel (hiveConstraint n) f)
    (e : GridEdge n) (v : DualNode n) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hSum : α + β = 1)
    (hAt : reflectedDualPoint f v = α • reflectedDualPoint f (dualSource e) +
      β • reflectedDualPoint f (dualTarget e)) :
    lineCoordinate (reflectedDirection e.orientation) (reflectedDualPoint g v) =
      lineCoordinate (reflectedDirection e.orientation) (reflectedDualPoint g (dualSource e)) := by
  obtain ⟨h₁, h₂⟩ := dualNodeAffine_contacts_of_edge_incidence hf e v hα hβ hSum hAt
  have hc := (dualEdge_endContacts g e).1
  rw [lineCoordinate_node_eq_edge_difference, lineCoordinate_node_eq_edge_difference,
    dualNodeAffine_contact_of_activeKernel hf hg v _ h₁,
    dualNodeAffine_contact_of_activeKernel hf hg v _ h₂, hc.1, hc.2]

end QtSelection.LR.Hive.Measure.Inflation
