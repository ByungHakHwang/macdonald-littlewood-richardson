import QtSelection.LR.Hive.Measure.Dual.NodeIncidence

/-!
# Nonparallel dual segments meet only at endpoints

An interior crossing would give two affine blends with the same slopes.
Each blend contacts its primal unit edge. Strict positivity of the blend
forces both planes to contact both primal edges, and their different
directions then force equality of each pair of reflected endpoints.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone

variable {n : ℕ} {f : Vertex n → ℝ}

private def segmentBlend (f : Vertex n → ℝ) (e : GridEdge n) (α β : ℝ) : AffineLabel :=
  affineBlend (dualNodeAffine f (dualSource e)) (dualNodeAffine f (dualTarget e)) α β

private theorem segmentBlend_coordinates (f : Vertex n → ℝ)
    (e : GridEdge n) (α β : ℝ) :
    ((segmentBlend f e α β).deltaI,
      (segmentBlend f e α β).deltaJ + (segmentBlend f e α β).deltaI) =
      α • reflectedDualPoint f (dualSource e) + β • reflectedDualPoint f (dualTarget e) := by
  rw [reflectedDualPoint_eq_nodeAffine, reflectedDualPoint_eq_nodeAffine]
  apply Prod.ext
  · rfl
  · simp only [segmentBlend, affineBlend, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring

private theorem segmentBlend_supports (hf : f ∈ positiveHiveLabels n)
    (e : GridEdge n) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hSum : α + β = 1)
    (p : Vertex n) : f p ≤ (segmentBlend f e α β).atVertex p := by
  rw [segmentBlend, affineBlend_atVertex]
  calc
    f p = α * f p + β * f p := by rw [← add_mul, hSum, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (label_le_dualNodeAffine hf _ p) hα)
      (mul_le_mul_of_nonneg_left (label_le_dualNodeAffine hf _ p) hβ)

private theorem segmentBlend_contacts (f : Vertex n → ℝ)
    (e : GridEdge n) {α β : ℝ} (hSum : α + β = 1) :
    (segmentBlend f e α β).atVertex (edgeContactVertices e).1 = f (edgeContactVertices e).1 ∧
      (segmentBlend f e α β).atVertex (edgeContactVertices e).2 = f (edgeContactVertices e).2 := by
  have h := dualEdge_endContacts f e
  exact ⟨by rw [segmentBlend, affineBlend_atVertex, h.1.1, h.2.1, ← add_mul, hSum, one_mul],
    by rw [segmentBlend, affineBlend_atVertex, h.1.2, h.2.2, ← add_mul, hSum, one_mul]⟩

private theorem eq_of_two_lineCoordinates {p q : ℝ × ℝ} {d e : EdgeOrientation}
    (hne : d ≠ e) (hd : lineCoordinate d p = lineCoordinate d q)
    (he : lineCoordinate e p = lineCoordinate e q) : p = q := by
  cases d <;> cases e <;> try exact (hne rfl).elim
  all_goals
    simp only [lineCoordinate] at hd he
    apply Prod.ext <;> linarith

/-- A strict convex intersection of the reflected segments associated to
two different primal edge directions forces the first edge to collapse. -/
theorem reflectedDualPoint_eq_of_strict_crossing
    (hf : f ∈ positiveHiveLabels n) (e₁ e₂ : GridEdge n) (hDirection : e₁.orientation ≠ e₂.orientation)
    {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hSum₁ : α + β = 1) (hSum₂ : γ + δ = 1)
    (hAt : α • reflectedDualPoint f (dualSource e₁) + β • reflectedDualPoint f (dualTarget e₁) =
      γ • reflectedDualPoint f (dualSource e₂) + δ • reflectedDualPoint f (dualTarget e₂)) :
    reflectedDualPoint f (dualSource e₁) = reflectedDualPoint f (dualTarget e₁) := by
  let a := segmentBlend f e₁ α β
  let b := segmentBlend f e₂ γ δ
  have ha := segmentBlend_contacts f e₁ hSum₁
  have hb := segmentBlend_contacts f e₂ hSum₂
  rw [← segmentBlend_coordinates, ← segmentBlend_coordinates] at hAt
  have hi : a.deltaI = b.deltaI := congrArg Prod.fst hAt
  have hs : a.deltaJ + a.deltaI = b.deltaJ + b.deltaI := congrArg Prod.snd hAt
  have hj : a.deltaJ = b.deltaJ := add_right_cancel (hi ▸ hs)
  have hab : a = b := supportedAffine_eq_of_same_gradient a b hj hi
    (segmentBlend_supports hf e₁ hα.le hβ.le hSum₁)
    (segmentBlend_supports hf e₂ hγ.le hδ.le hSum₂)
    (edgeContactVertices e₁).1 (edgeContactVertices e₂).1 ha.1 hb.1
  have hBoth (p : Vertex n) (hp : b.atVertex p = f p) :
      (dualNodeAffine f (dualSource e₁)).atVertex p = f p ∧
        (dualNodeAffine f (dualTarget e₁)).atVertex p = f p := by
    have hc : 0 ≤ (dualNodeAffine f (dualSource e₁)).atVertex p - f p :=
      sub_nonneg.mpr (label_le_dualNodeAffine hf _ p)
    have hd : 0 ≤ (dualNodeAffine f (dualTarget e₁)).atVertex p - f p :=
      sub_nonneg.mpr (label_le_dualNodeAffine hf _ p)
    have hfP : a.atVertex p = f p := hab ▸ hp
    change (segmentBlend f e₁ α β).atVertex p = f p at hfP
    rw [segmentBlend, affineBlend_atVertex] at hfP
    have hsum :
        α * ((dualNodeAffine f (dualSource e₁)).atVertex p - f p) +
          β * ((dualNodeAffine f (dualTarget e₁)).atVertex p - f p) = 0 := by
      rw [mul_sub, mul_sub]
      linear_combination hfP - (f p) * hSum₁
    have hC := le_antisymm (by linarith [mul_nonneg hβ.le hd]) (mul_nonneg hα.le hc)
    have hD := le_antisymm (by linarith [mul_nonneg hα.le hc]) (mul_nonneg hβ.le hd)
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hC).resolve_left hα.ne'),
      sub_eq_zero.mp ((mul_eq_zero.mp hD).resolve_left hβ.ne')⟩
  have h₁ := dualEdge_endContacts f e₁
  have h₂p := hBoth _ hb.1
  have h₂q := hBoth _ hb.2
  have hDir : reflectedDirection e₁.orientation ≠ reflectedDirection e₂.orientation := by
    intro h
    exact hDirection (by simpa using congrArg reflectedDirection h)
  apply eq_of_two_lineCoordinates hDir
  · rw [lineCoordinate_node_eq_edge_difference, lineCoordinate_node_eq_edge_difference,
      h₁.1.1, h₁.1.2, h₁.2.1, h₁.2.2]
  · rw [lineCoordinate_node_eq_edge_difference, lineCoordinate_node_eq_edge_difference,
      h₂p.1, h₂q.1, h₂p.2, h₂q.2]

end QtSelection.LR.Hive.Measure.Inflation
