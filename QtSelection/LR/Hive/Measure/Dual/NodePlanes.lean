import QtSelection.LR.Hive.Measure.Dual.BoundaryPlanes
import QtSelection.LR.Hive.Measure.Dual.StableIncidence
import QtSelection.LR.Hive.Measure.FiniteCoordinates

/-!
# Affine representatives of every dual node

The contact gap of each interior triangle and each boundary ray is a
nonnegative linear function of the primal labels. This gives a uniform
notion of persistent contact for the entire reflected dual network.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone

variable {n : ℕ} {f g : Vertex n → ℝ}

/-- The plane representing a triangle node or a ray node. -/
def dualNodeAffine (f : Vertex n → ℝ) : DualNode n → AffineLabel
  | .inl t => triangleAffine f t
  | .inr a => boundaryAffine f a.val.orientation (boundaryGridIndex a)

/-- Every dual node is located at the reflected gradient of its plane. -/
theorem reflectedDualPoint_eq_nodeAffine (f : Vertex n → ℝ) (v : DualNode n) :
    reflectedDualPoint f v = ((dualNodeAffine f v).deltaI,
      (dualNodeAffine f v).deltaJ + (dualNodeAffine f v).deltaI) := by
  rcases v with t | a
  · exact reflectedDualPoint_triangle f t
  · obtain ⟨⟨d, k⟩, rfl⟩ := (boundaryGridEquiv n).surjective a
    simpa only [boundaryGridEquiv, Equiv.coe_fn_mk, dualNodeAffine, boundaryGridEdge_orientation,
      boundaryGridIndex_boundaryGridEdge] using reflectedDualPoint_eq_boundaryAffine f d k

theorem label_le_dualNodeAffine (hf : f ∈ positiveHiveLabels n)
    (v : DualNode n) (p : Vertex n) : f p ≤ (dualNodeAffine f v).atVertex p := by
  rcases v with t | a
  · exact label_le_triangleAffine (mem_positiveHiveLabels_iff.mp hf).2.1 t p
  · exact label_le_boundaryAffine hf a.val.orientation (boundaryGridIndex a) p

theorem dualNodeAffine_exists_contact (f : Vertex n → ℝ) (v : DualNode n) :
    ∃ p : Vertex n, (dualNodeAffine f v).atVertex p = f p := by
  rcases v with t | a
  · obtain ⟨p, hp⟩ : (triangleVertices t).Nonempty := by
      cases t <;> exact ⟨_, Finset.mem_insert_self ..⟩
    exact ⟨p, triangleAffine_atVertex f t hp⟩
  · let d := a.val.orientation
    let k := boundaryGridIndex a
    exact ⟨(boundaryEdgeVertices d k).1, (boundaryAffine_eq_at_edgeVertices f d k).1⟩

private def boundaryDensityIndex (d : EdgeOrientation) (k : Fin n) : DensityIndex n :=
  match d with
  | .vertical => .vertical 0 k.val (Nat.zero_le _) k.isLt
  | .horizontal => .horizontal k.val n k.isLt le_rfl
  | .diagonal => .diagonal k.val k.val le_rfl k.isLt

private def boundaryDensityLinear (d : EdgeOrientation) (k : Fin n) :
    (Vertex n → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj (boundaryDensityIndex d k)).comp (densityLinear n)

@[simp] private theorem boundaryDensityLinear_apply (f : Vertex n → ℝ)
    (d : EdgeOrientation) (k : Fin n) :
    boundaryDensityLinear d k f = boundaryEdgeDensity f d k := by
  cases d <;> rfl

/-- The difference between a node representative and the primal labelling
at a given point is a linear functional on primal labels. -/
def nodeContactGap (v : DualNode n) (p : Vertex n) : (Vertex n → ℝ) →ₗ[ℝ] ℝ :=
  match v with
  | .inl t => contactGapLinear t p
  | .inr a =>
    let d := a.val.orientation
    let k := boundaryGridIndex a
    contactGapLinear (.inl (triangleAtBoundaryEdge d k)) p +
      boundaryNormal d p • boundaryDensityLinear d k

@[simp] theorem nodeContactGap_apply (f : Vertex n → ℝ) (v : DualNode n) (p : Vertex n) :
    nodeContactGap v p f = (dualNodeAffine f v).atVertex p - f p := by
  rcases v with t | a
  · rfl
  · simp only [nodeContactGap, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      boundaryDensityLinear_apply, dualNodeAffine, boundaryAffine_atVertex]
    let d := a.val.orientation
    let k := boundaryGridIndex a
    change ((triangleAffine f (.inl (triangleAtBoundaryEdge d k))).atVertex p - f p) +
        boundaryNormal d p * boundaryEdgeDensity f d k =
      (triangleAffine f (.inl (triangleAtBoundaryEdge d k))).atVertex p +
        boundaryEdgeDensity f d k * boundaryNormal d p - f p
    ring

/-- Tight contact of any dual node persists on every signed active direction. -/
theorem dualNodeAffine_contact_of_activeKernel
    (hf : f ∈ positiveHiveLabels n) (hg : g ∈ activeKernel (hiveConstraint n) f)
    (v : DualNode n) (p : Vertex n) (h : (dualNodeAffine f v).atVertex p = f p) :
    (dualNodeAffine g v).atVertex p = g p := by
  have hL := nonnegativeLinear_eq_zero_of_activeKernel (nodeContactGap v p)
    (fun z hz ↦ by rw [nodeContactGap_apply]; exact sub_nonneg.mpr (label_le_dualNodeAffine hz v p))
    hf (by rw [nodeContactGap_apply, h, sub_self]) hg
  rw [nodeContactGap_apply] at hL
  exact sub_eq_zero.mp hL

/-- Two concave dual representatives at the same location have the same
plane, including the affine constant. -/
theorem dualNodeAffine_eq_iff_point_eq (hf : f ∈ positiveHiveLabels n)
    (u v : DualNode n) :
    dualNodeAffine f u = dualNodeAffine f v ↔ reflectedDualPoint f u = reflectedDualPoint f v := by
  rw [reflectedDualPoint_eq_nodeAffine, reflectedDualPoint_eq_nodeAffine]
  constructor
  · intro h
    rw [h]
  · intro h
    have hI := congrArg Prod.fst h
    have hS := congrArg Prod.snd h
    have hJ : (dualNodeAffine f u).deltaJ = (dualNodeAffine f v).deltaJ := by dsimp at hI hS; linarith
    obtain ⟨p, hp⟩ := dualNodeAffine_exists_contact f u
    obtain ⟨q, hq⟩ := dualNodeAffine_exists_contact f v
    exact supportedAffine_eq_of_same_gradient _ _ hJ hI
      (label_le_dualNodeAffine hf u) (label_le_dualNodeAffine hf v) p q hp hq

end QtSelection.LR.Hive.Measure.Inflation
