import QtSelection.LR.Hive.Measure.Dual.NodePlanes
import QtSelection.LR.Hive.Measure.Attachments

/-!
# Stability of equal boundary-row blocks

A repeated boundary part is a zero exit density between its two rows.
The positive hive cone forces that density to vanish in every direction
of the minimal face. This propagates through the entire block.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone

variable {n : ℕ} {f g : Vertex n → ℝ}

/-- The part of the boundary attached to the indicated zero-based primal row. -/
def boundaryRowPart (f : Vertex n → ℝ) (d : EdgeOrientation) (i : ℕ) : ℝ :=
  match d with
  | .vertical => leftPart f (i + 1)
  | .horizontal => rightPart f (i + 1)
  | .diagonal => outputPart f (i + 1)

/-- A boundary row outside the grid has zero part. -/
theorem boundaryRowPart_eq_zero_of_le (f : Vertex n → ℝ) (d : EdgeOrientation) {i : ℕ}
    (hi : n ≤ i) : boundaryRowPart f d i = 0 := by
  cases d <;> simp [boundaryRowPart, leftPart, rightPart, outputPart, Nat.not_lt.mpr hi]

private def boundaryRowGapIndex (d : EdgeOrientation) (i : ℕ) (hi : i + 1 ≤ n) :
    DensityIndex n :=
  match d with
  | .vertical => .rayLeft (i + 1) hi
  | .horizontal => .rayRight (i + 1) hi
  | .diagonal => .rayDiagonal (i + 1) hi

private theorem density_boundaryRowGapIndex (f : Vertex n → ℝ) (d : EdgeOrientation) (i : ℕ)
    (hi : i + 1 ≤ n) :
    density f (boundaryRowGapIndex d i hi) = boundaryRowPart f d i - boundaryRowPart f d (i + 1) := by
  cases d <;> simp [boundaryRowGapIndex, density, boundaryRowPart, leftRay, rightRay, diagonalRay]

/-- A tight density vanishes on every active hive direction. -/
theorem density_eq_zero_of_activeKernel (hf : f ∈ positiveHiveLabels n)
    (hg : g ∈ activeKernel (hiveConstraint n) f) (i : DensityIndex n)
    (hi : density f i = 0) : density g i = 0 :=
  nonnegativeLinear_eq_zero_of_activeKernel ((LinearMap.proj i).comp (densityLinear n))
    (fun _ hz ↦ density_nonnegative hz i) hf hi hg

/-- The native boundary parts form a weakly decreasing padded sequence. -/
theorem boundaryRowPart_antitone (hf : f ∈ positiveHiveLabels n) (d : EdgeOrientation) :
    Antitone (boundaryRowPart f d) := by
  apply antitone_nat_of_succ_le
  intro i
  by_cases hi : i < n
  · have h := density_nonnegative hf (boundaryRowGapIndex d i (Nat.succ_le_of_lt hi))
    rw [density_boundaryRowGapIndex] at h
    exact sub_nonneg.mp h
  · rw [boundaryRowPart_eq_zero_of_le _ _ (by omega : n ≤ i + 1),
      boundaryRowPart_eq_zero_of_le _ _ (Nat.le_of_not_lt hi)]

private theorem boundaryRowPart_succ_eq_of_activeKernel (hf : f ∈ positiveHiveLabels n)
    (hg : g ∈ activeKernel (hiveConstraint n) f) (d : EdgeOrientation) (i : ℕ)
    (h : boundaryRowPart f d i = boundaryRowPart f d (i + 1)) :
    boundaryRowPart g d i = boundaryRowPart g d (i + 1) := by
  by_cases hi : i < n
  · apply sub_eq_zero.mp
    rw [← density_boundaryRowGapIndex g d i (Nat.succ_le_of_lt hi)]
    apply density_eq_zero_of_activeKernel hf hg
    rw [density_boundaryRowGapIndex, h, sub_self]
  · rw [boundaryRowPart_eq_zero_of_le _ _ (Nat.le_of_not_lt hi),
      boundaryRowPart_eq_zero_of_le _ _ (by omega : n ≤ i + 1)]

private theorem eq_on_blocks_of_antitone {a b : ℕ → ℝ} (ha : Antitone a)
    (hb : ∀ i, a i = a (i + 1) → b i = b (i + 1)) {i j : ℕ} (h : a i = a j) :
    b i = b j := by
  have forward (u v : ℕ) : u ≤ v → a u = a v → b u = b v := by
    intro huv
    induction v, huv using Nat.le_induction with
    | base => intro _; rfl
    | succ v huv ih =>
      intro he
      have hMid : a u = a v := le_antisymm (he.trans_le (ha (Nat.le_succ v))) (ha huv)
      exact (ih hMid).trans (hb v (hMid.symm.trans he))
  rcases le_total i j with hij | hji
  · exact forward i j hij h
  · exact (forward j i hji h.symm).symm

/-- Entries of the same boundary block remain equal along every active direction. -/
theorem boundaryRowPart_eq_of_activeKernel (hf : f ∈ positiveHiveLabels n)
    (hg : g ∈ activeKernel (hiveConstraint n) f) (d : EdgeOrientation) {i j : ℕ}
    (h : boundaryRowPart f d i = boundaryRowPart f d j) :
    boundaryRowPart g d i = boundaryRowPart g d j :=
  eq_on_blocks_of_antitone (boundaryRowPart_antitone hf d)
    (boundaryRowPart_succ_eq_of_activeKernel hf hg d) h

/-- A zero part stays zero, including the padded zero block of the boundary. -/
theorem boundaryRowPart_eq_zero_of_activeKernel (hf : f ∈ positiveHiveLabels n)
    (hg : g ∈ activeKernel (hiveConstraint n) f) (d : EdgeOrientation) {i : ℕ}
    (h : boundaryRowPart f d i = 0) : boundaryRowPart g d i = 0 := by
  have hf0 := boundaryRowPart_eq_zero_of_le f d (i := n) le_rfl
  have hg0 := boundaryRowPart_eq_zero_of_le g d (i := n) le_rfl
  exact (boundaryRowPart_eq_of_activeKernel hf hg d (h.trans hf0.symm)).trans hg0

theorem reflectedDualPoint_boundary_eq_iff_rowPart_eq (f : Vertex n → ℝ)
    (d : EdgeOrientation) (i j : Fin n) :
    reflectedDualPoint f (.inr (boundaryGridEdge d i)) =
      reflectedDualPoint f (.inr (boundaryGridEdge d j)) ↔
        boundaryRowPart f d i.val = boundaryRowPart f d j.val := by
  rw [reflectedDualPoint_boundary, reflectedDualPoint_boundary]
  cases d <;> simp [boundaryRowPart]

/-- Coincident reflected ray positions on one side stay coincident along the active face. -/
theorem reflectedDualPoint_boundary_eq_of_activeKernel (hf : f ∈ positiveHiveLabels n)
    (hg : g ∈ activeKernel (hiveConstraint n) f) (d : EdgeOrientation) (i j : Fin n)
    (h : reflectedDualPoint f (.inr (boundaryGridEdge d i)) =
      reflectedDualPoint f (.inr (boundaryGridEdge d j))) :
    reflectedDualPoint g (.inr (boundaryGridEdge d i)) =
      reflectedDualPoint g (.inr (boundaryGridEdge d j)) :=
  (reflectedDualPoint_boundary_eq_iff_rowPart_eq g d i j).mpr
    (boundaryRowPart_eq_of_activeKernel hf hg d
      ((reflectedDualPoint_boundary_eq_iff_rowPart_eq f d i j).mp h))

/-- The boundary row functional on one of the actual rows. -/
def boundaryRowPartLinear (d : EdgeOrientation) (i : Fin n) : (Vertex n → ℝ) →ₗ[ℝ] ℝ :=
  let diff (p q : Vertex n) : (Vertex n → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj p : (Vertex n → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj q
  match d with
  | .vertical => diff (Vertex.left n i.succ) (Vertex.left n i.castSucc)
  | .horizontal => diff (Vertex.right n i.succ) (Vertex.right n i.castSucc)
  | .diagonal => diff (Vertex.diagonal n i.succ) (Vertex.diagonal n i.castSucc)

@[simp] theorem boundaryRowPartLinear_apply (f : Vertex n → ℝ) (d : EdgeOrientation) (i : Fin n) :
    boundaryRowPartLinear d i f = boundaryRowPart f d i.val := by
  have hi : 0 < i.val + 1 ∧ i.val + 1 ≤ n := ⟨Nat.succ_pos _, Nat.succ_le_of_lt i.isLt⟩
  cases d with
  | vertical =>
    change f (Vertex.left n i.succ) - f (Vertex.left n i.castSucc) = leftPart f (i.val + 1)
    rw [leftPart, ite_eq_left hi, Nat.add_sub_cancel,
      valueAt_chart f (Nat.zero_le _) hi.2, valueAt_chart f (Nat.zero_le _) i.isLt.le]
    rfl
  | horizontal =>
    change f (Vertex.right n i.succ) - f (Vertex.right n i.castSucc) = rightPart f (i.val + 1)
    rw [rightPart, ite_eq_left hi, Nat.add_sub_cancel,
      valueAt_chart f hi.2 le_rfl, valueAt_chart f i.isLt.le le_rfl]
    rfl
  | diagonal =>
    change f (Vertex.diagonal n i.succ) - f (Vertex.diagonal n i.castSucc) = outputPart f (i.val + 1)
    rw [outputPart, ite_eq_left hi, Nat.add_sub_cancel,
      valueAt_chart f le_rfl hi.2, valueAt_chart f le_rfl i.isLt.le]
    rfl

/-- A row at the total outgoing weight stays at that weight along each active direction. -/
theorem boundaryRowPart_eq_outputPart_of_activeKernel (hf : f ∈ positiveHiveLabels n)
    (hg : g ∈ activeKernel (hiveConstraint n) f) (d : EdgeOrientation) {i : ℕ}
    (h : boundaryRowPart f d i = outputPart f 1) :
    boundaryRowPart g d i = outputPart g 1 := by
  have transfer (e : DensityIndex n)
      (he : ∀ z : Vertex n → ℝ, density z e = outputPart z 1 - boundaryRowPart z d 0) :
      boundaryRowPart g d i = outputPart g 1 := by
    have ha := boundaryRowPart_antitone hf d (Nat.zero_le i)
    have hExit := density_nonnegative hf e
    rw [he] at hExit
    have hb : boundaryRowPart f d 0 ≤ outputPart f 1 := sub_nonneg.mp hExit
    have hFirst : boundaryRowPart f d i = boundaryRowPart f d 0 :=
      le_antisymm ha (hb.trans_eq h.symm)
    have hz : density f e = 0 := by rw [he, ← hFirst, h, sub_self]
    have hgZ := density_eq_zero_of_activeKernel hf hg e hz
    rw [he, sub_eq_zero] at hgZ
    exact (boundaryRowPart_eq_of_activeKernel hf hg d hFirst).trans hgZ.symm
  cases d with
  | vertical => exact transfer (.rayLeft 0 (Nat.zero_le n)) (fun _ ↦ rfl)
  | horizontal => exact transfer (.rayRight 0 (Nat.zero_le n)) (fun _ ↦ rfl)
  | diagonal => exact boundaryRowPart_eq_of_activeKernel hf hg .diagonal (j := 0) h

/-- Coincident reflected ray nodes remain coincident even when they arise
from different primal sides and meet at a corner. -/
theorem reflectedBoundaryPoints_eq_of_activeKernel (hf : f ∈ positiveHiveLabels n)
    (hg : g ∈ activeKernel (hiveConstraint n) f) (d e : EdgeOrientation) (i j : Fin n)
    (h : reflectedDualPoint f (.inr (boundaryGridEdge d i)) =
      reflectedDualPoint f (.inr (boundaryGridEdge e j))) :
    reflectedDualPoint g (.inr (boundaryGridEdge d i)) =
      reflectedDualPoint g (.inr (boundaryGridEdge e j)) := by
  have atZero (d : EdgeOrientation) (k : Fin n) (h : boundaryRowPart f d k.val = 0) :
      boundaryRowPart g d k.val = 0 := boundaryRowPart_eq_zero_of_activeKernel hf hg d h
  have atTop (d : EdgeOrientation) (k : Fin n) (h : boundaryRowPart f d k.val = outputPart f 1) :
      boundaryRowPart g d k.val = outputPart g 1 :=
    boundaryRowPart_eq_outputPart_of_activeKernel hf hg d h
  cases d <;> cases e
  case vertical.vertical => exact reflectedDualPoint_boundary_eq_of_activeKernel hf hg _ i j h
  case horizontal.horizontal => exact reflectedDualPoint_boundary_eq_of_activeKernel hf hg _ i j h
  case diagonal.diagonal => exact reflectedDualPoint_boundary_eq_of_activeKernel hf hg _ i j h
  all_goals simp only [reflectedDualPoint_boundary, Prod.mk.injEq] at h ⊢
  case vertical.horizontal =>
    exact ⟨atZero .vertical i h.1, (atTop .horizontal j h.2.symm).symm⟩
  case vertical.diagonal =>
    have hi := atTop .vertical i (h.1.trans h.2.symm)
    have hj := atTop .diagonal j h.2.symm
    exact ⟨hi.trans hj.symm, hj.symm⟩
  case horizontal.vertical =>
    exact ⟨(atZero .vertical j h.1.symm).symm, atTop .horizontal i h.2⟩
  case horizontal.diagonal =>
    have hi := atZero .horizontal i (h.2.trans h.1.symm)
    have hj := atZero .diagonal j h.1.symm
    exact ⟨hj.symm, hi.trans hj.symm⟩
  case diagonal.vertical =>
    have hi := atTop .diagonal i h.2
    have hj := atTop .vertical j (h.1.symm.trans h.2)
    exact ⟨hi.trans hj.symm, hi⟩
  case diagonal.horizontal =>
    have hi := atZero .diagonal i h.1
    have hj := atZero .horizontal j (h.2.symm.trans h.1)
    exact ⟨hi, hi.trans hj.symm⟩

private theorem reflectedTriangleNode_eq_of_activeKernel (hf : f ∈ positiveHiveLabels n)
    (hg : g ∈ activeKernel (hiveConstraint n) f) (t : UnitTriangle n) (v : DualNode n)
    (h : reflectedDualPoint f (.inl t) = reflectedDualPoint f v) :
    reflectedDualPoint g (.inl t) = reflectedDualPoint g v := by
  have hAff := (dualNodeAffine_eq_iff_point_eq hf (.inl t) v).mpr h
  have hgAff : dualNodeAffine g (.inl t) = dualNodeAffine g v := by
    apply (triangleAffine_eq_iff_vertexLabels g t (dualNodeAffine g v)).mpr
    intro p hp
    apply dualNodeAffine_contact_of_activeKernel hf hg v p
    rw [← hAff]
    exact triangleAffine_atVertex f t hp
  rw [reflectedDualPoint_eq_nodeAffine, reflectedDualPoint_eq_nodeAffine, hgAff]

/-- Every pair of coincident reflected nodes remains coincident along the active face. -/
theorem reflectedDualPoint_node_eq_of_activeKernel (hf : f ∈ positiveHiveLabels n)
    (hg : g ∈ activeKernel (hiveConstraint n) f) (u v : DualNode n)
    (h : reflectedDualPoint f u = reflectedDualPoint f v) :
    reflectedDualPoint g u = reflectedDualPoint g v := by
  rcases u with t | a
  · exact reflectedTriangleNode_eq_of_activeKernel hf hg t v h
  rcases v with t | b
  · exact (reflectedTriangleNode_eq_of_activeKernel hf hg t (.inr a) h.symm).symm
  obtain ⟨⟨d, i⟩, rfl⟩ := (boundaryGridEquiv n).surjective a
  obtain ⟨⟨e, j⟩, rfl⟩ := (boundaryGridEquiv n).surjective b
  exact reflectedBoundaryPoints_eq_of_activeKernel hf hg d e i j h

end QtSelection.LR.Hive.Measure.Inflation
