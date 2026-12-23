import QtSelection.LR.Hive.Measure.Dual.StableVertices

/-!
# Supporting planes for the dual boundary nodes

The source triangle plane can be tilted outward while retaining contact
with the primal boundary edge. The tilt amount is the primal boundary
density. The resulting slopes are exactly the reflected dual ray point.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone

variable {n : ℕ} {f : Vertex n → ℝ}

/-- The two primal vertices of a unit boundary edge. -/
def boundaryEdgeVertices (d : EdgeOrientation) (k : Fin n) : Vertex n × Vertex n :=
  have hk := k.isLt
  match d with
  | .vertical =>
    (Vertex.chart n 0 k.val (Nat.zero_le _) hk.le,
      Vertex.chart n 0 (k.val + 1) (Nat.zero_le _) (Nat.succ_le_of_lt hk))
  | .horizontal =>
    (Vertex.chart n k.val n hk.le le_rfl,
      Vertex.chart n (k.val + 1) n (Nat.succ_le_of_lt hk) le_rfl)
  | .diagonal =>
    (Vertex.chart n k.val k.val le_rfl hk.le,
      Vertex.chart n (k.val + 1) (k.val + 1) le_rfl (Nat.succ_le_of_lt hk))

theorem boundaryEdgeVertices_mem_triangle (d : EdgeOrientation) (k : Fin n) :
    (boundaryEdgeVertices d k).1 ∈ triangleVertices (.inl (triangleAtBoundaryEdge d k)) ∧
      (boundaryEdgeVertices d k).2 ∈ triangleVertices (.inl (triangleAtBoundaryEdge d k)) := by
  have hk := k.isLt
  have hLast : n - 1 + 1 = n := by omega
  cases d
  · exact ⟨Finset.mem_insert_self .., Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩
  · simp only [boundaryEdgeVertices, triangleAtBoundaryEdge, triangleVertices, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · right
      left
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact Fin.ext hLast.symm
    · right
      right
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact Fin.ext hLast.symm
  · exact ⟨Finset.mem_insert_self .., Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

/-- The nonnegative inward normal of one primal boundary side. -/
def boundaryNormal (d : EdgeOrientation) (p : Vertex n) : ℝ :=
  match d with
  | .vertical => (p.val.1.val : ℝ)
  | .horizontal => (n : ℝ) - p.val.2.val
  | .diagonal => (p.val.2.val : ℝ) - p.val.1.val

theorem boundaryNormal_nonneg (d : EdgeOrientation) (p : Vertex n) :
    0 ≤ boundaryNormal d p := by
  cases d
  · exact Nat.cast_nonneg _
  · exact sub_nonneg.mpr (by exact_mod_cast Nat.le_of_lt_succ p.val.2.isLt)
  · exact sub_nonneg.mpr (by exact_mod_cast p.property)

theorem boundaryNormal_eq_zero (d : EdgeOrientation) (k : Fin n) :
    boundaryNormal d (boundaryEdgeVertices d k).1 = 0 ∧
      boundaryNormal d (boundaryEdgeVertices d k).2 = 0 := by
  cases d <;> simp [boundaryNormal, boundaryEdgeVertices, Vertex.chart]

/-- The affine representative of the dual ray at the boundary. -/
def boundaryAffine (f : Vertex n → ℝ) (d : EdgeOrientation) (k : Fin n) : AffineLabel :=
  let a := triangleAffine f (.inl (triangleAtBoundaryEdge d k))
  let v := boundaryEdgeDensity f d k
  match d with
  | .vertical => ⟨a.deltaJ + v, a.deltaI, a.intercept⟩
  | .horizontal => ⟨a.deltaJ, a.deltaI - v, a.intercept + v * n⟩
  | .diagonal => ⟨a.deltaJ - v, a.deltaI + v, a.intercept⟩

/-- Tilting increases the affine function by the edge density times its
inward normal and vanishes along the shared boundary side. -/
theorem boundaryAffine_atVertex (f : Vertex n → ℝ) (d : EdgeOrientation)
    (k : Fin n) (p : Vertex n) :
    (boundaryAffine f d k).atVertex p =
      (triangleAffine f (.inl (triangleAtBoundaryEdge d k))).atVertex p +
        boundaryEdgeDensity f d k * boundaryNormal d p := by
  cases d <;> dsimp only [boundaryAffine, boundaryNormal, AffineLabel.atVertex] <;> ring

theorem boundaryEdgeDensity_nonneg (hf : f ∈ positiveHiveLabels n)
    (d : EdgeOrientation) (k : Fin n) : 0 ≤ boundaryEdgeDensity f d k := by
  have h := dualEdgeLength_nonneg hf (boundaryGridEdge d k).val
  rw [dualEdgeLength_of_boundary] at h
  simpa using h

/-- The affine representative is a supporting plane for every positive hive. -/
theorem label_le_boundaryAffine (hf : f ∈ positiveHiveLabels n)
    (d : EdgeOrientation) (k : Fin n) (p : Vertex n) :
    f p ≤ (boundaryAffine f d k).atVertex p := by
  rw [boundaryAffine_atVertex]
  exact (label_le_triangleAffine (mem_positiveHiveLabels_iff.mp hf).2.1 _ p).trans
    (le_add_of_nonneg_right (mul_nonneg (boundaryEdgeDensity_nonneg hf d k) (boundaryNormal_nonneg d p)))

theorem boundaryAffine_eq_at_edgeVertices (f : Vertex n → ℝ) (d : EdgeOrientation)
    (k : Fin n) :
    (boundaryAffine f d k).atVertex (boundaryEdgeVertices d k).1 = f (boundaryEdgeVertices d k).1 ∧
      (boundaryAffine f d k).atVertex (boundaryEdgeVertices d k).2 = f (boundaryEdgeVertices d k).2 := by
  have ha := boundaryEdgeVertices_mem_triangle d k
  have hn := boundaryNormal_eq_zero d k
  exact ⟨by rw [boundaryAffine_atVertex, hn.1, mul_zero, add_zero, triangleAffine_atVertex f _ ha.1],
    by rw [boundaryAffine_atVertex, hn.2, mul_zero, add_zero, triangleAffine_atVertex f _ ha.2]⟩

/-- The boundary affine slopes give exactly the position of the reflected
dual ray node, including a ray reached by a zero-length segment. -/
theorem reflectedDualPoint_eq_boundaryAffine (f : Vertex n → ℝ) (d : EdgeOrientation) (k : Fin n) :
    reflectedDualPoint f (.inr (boundaryGridEdge d k)) =
      ((boundaryAffine f d k).deltaI, (boundaryAffine f d k).deltaJ + (boundaryAffine f d k).deltaI) := by
  have h := reflectedDualPoint_sub_eq f (boundaryGridEdge d k).val
  rw [dualTarget_of_boundary, dualSource_boundaryGridEdge, dualEdgeLength_of_boundary,
    boundaryGridEdge_orientation, boundaryGridIndex_boundaryGridEdge, reflectedDualPoint_triangle] at h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  apply Prod.ext
  all_goals
    cases d <;>
    simp only [boundaryAffine, nativeDirectionVector, reflectedDirection, Prod.fst_sub,
      Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂ ⊢ <;> linarith

end QtSelection.LR.Hive.Measure.Inflation
