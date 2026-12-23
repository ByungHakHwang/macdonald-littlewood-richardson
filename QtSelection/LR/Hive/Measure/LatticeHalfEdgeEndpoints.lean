import QtSelection.LR.Hive.Measure.LatticeVertexTransfers

/-!
# Native endpoints of lattice density indices

Each bounded density is read in two opposite slots at its adjacent
endpoints. An exit ray is read only at its single boundary anchor.
-/

namespace QtSelection.LR.Hive.Measure

open Saturation

variable {n : ℕ}

/-- The first endpoint and its outward slot for a bounded edge or ray. -/
def DensityIndex.firstHalfEdge : DensityIndex n → Vertex n × VertexHalfEdge EdgeOrientation
  | .vertical j i hj hi => ⟨Vertex.chart n j i hj hi.le, (true, .vertical)⟩
  | .horizontal j i hj hi => ⟨Vertex.chart n j i hj.le hi, (true, .horizontal)⟩
  | .diagonal j i hj hi => ⟨Vertex.chart n (j + 1) (i + 1) (by omega) (by omega), (true, .diagonal)⟩
  | .rayLeft i hi => ⟨Vertex.chart n 0 i (Nat.zero_le _) hi, (true, .diagonal)⟩
  | .rayRight i hi => ⟨Vertex.chart n i n hi le_rfl, (true, .vertical)⟩
  | .rayDiagonal i hi => ⟨Vertex.chart n i i le_rfl hi, (true, .horizontal)⟩

/-- The opposite endpoint of a bounded edge. Rays have no opposite endpoint. -/
def DensityIndex.secondHalfEdge : DensityIndex n → Option (Vertex n × VertexHalfEdge EdgeOrientation)
  | .vertical j i hj hi => some ⟨Vertex.chart n j (i + 1) (by omega) (by omega), (false, .vertical)⟩
  | .horizontal j i hj hi => some ⟨Vertex.chart n (j + 1) i (by omega) hi, (false, .horizontal)⟩
  | .diagonal j i hj hi => some ⟨Vertex.chart n j i hj hi.le, (false, .diagonal)⟩
  | .rayLeft .. | .rayRight .. | .rayDiagonal .. => none

/-- The incident index characterizes the two possible native half-edge endpoints. -/
theorem vertexHalfEdgeIndex_eq_some_endpoints {p : Vertex n} {e : VertexHalfEdge EdgeOrientation}
    {i : DensityIndex n} (h : vertexHalfEdgeIndex p e = some i) :
    (p, e) = i.firstHalfEdge ∨ some (p, e) = i.secondHalfEdge := by
  rcases p with ⟨⟨⟨j, hj⟩, ⟨k, hk⟩⟩, hjk⟩
  rcases e with ⟨s, d⟩
  change j ≤ k at hjk
  cases s <;> cases d <;> simp only [vertexHalfEdgeIndex] at h
  all_goals split_ifs at h with hCase
  all_goals have hIndex := Option.some.inj h
  all_goals subst i
  all_goals simp only [DensityIndex.firstHalfEdge, DensityIndex.secondHalfEdge]
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | left
      apply Prod.ext
      · apply Subtype.ext
        apply Prod.ext <;> apply Fin.ext <;>
          first | rfl | (simp only [Vertex.chart, Fin.val_mk]; omega)
      · rfl
    | right
      apply congrArg some
      apply Prod.ext
      · apply Subtype.ext
        apply Prod.ext <;> apply Fin.ext <;>
          first | rfl | (simp only [Vertex.chart, Fin.val_mk]; omega)
      · rfl

private theorem firstHalfEdge_ne_second_at_same_vertex (i : DensityIndex n)
    {p : Vertex n} {e f : VertexHalfEdge EdgeOrientation}
    (he : (p, e) = i.firstHalfEdge) (hf : some (p, f) = i.secondHalfEdge) : False := by
  cases i <;> simp only [DensityIndex.firstHalfEdge, DensityIndex.secondHalfEdge] at he hf
  all_goals try contradiction
  all_goals have hF := Option.some.inj hf
  all_goals have hFirst := congrArg (fun endpoint : Vertex n × VertexHalfEdge EdgeOrientation ↦ endpoint.1) he
  all_goals have hSecond := congrArg (fun endpoint : Vertex n × VertexHalfEdge EdgeOrientation ↦ endpoint.1) hF
  all_goals have hVertex := hFirst.symm.trans hSecond
  all_goals first
    | have h := congrArg (fun q : Vertex n ↦ q.val.1.val) hVertex
      simp only [Vertex.chart, Fin.val_mk] at h
      omega
    | have h := congrArg (fun q : Vertex n ↦ q.val.2.val) hVertex
      simp only [Vertex.chart, Fin.val_mk] at h
      omega

/-- At a fixed vertex a density index is read in at most one slot. -/
theorem vertexHalfEdgeIndex_eq_of_same_vertex {p : Vertex n} {e f : VertexHalfEdge EdgeOrientation}
    {i : DensityIndex n} (he : vertexHalfEdgeIndex p e = some i) (hf : vertexHalfEdgeIndex p f = some i) :
    e = f := by
  rcases vertexHalfEdgeIndex_eq_some_endpoints he with he' | he' <;>
    rcases vertexHalfEdgeIndex_eq_some_endpoints hf with hf' | hf'
  · exact congrArg Prod.snd (he'.trans hf'.symm)
  · exact (firstHalfEdge_ne_second_at_same_vertex i he' hf').elim
  · exact (firstHalfEdge_ne_second_at_same_vertex i hf' he').elim
  · exact congrArg Prod.snd (Option.some.inj (he'.trans hf'.symm))

/-- The terminal vertex reached from a slot along its bounded unit edge. -/
def UnitHalfEdgeStep (p q : Vertex n) : VertexHalfEdge EdgeOrientation → Prop
  | (true, .vertical) => q.val.1.val = p.val.1.val ∧ q.val.2.val = p.val.2.val + 1
  | (false, .vertical) => p.val.1.val = q.val.1.val ∧ p.val.2.val = q.val.2.val + 1
  | (true, .horizontal) => q.val.1.val = p.val.1.val + 1 ∧ q.val.2.val = p.val.2.val
  | (false, .horizontal) => p.val.1.val = q.val.1.val + 1 ∧ p.val.2.val = q.val.2.val
  | (true, .diagonal) => p.val.1.val = q.val.1.val + 1 ∧ p.val.2.val = q.val.2.val + 1
  | (false, .diagonal) => q.val.1.val = p.val.1.val + 1 ∧ q.val.2.val = p.val.2.val + 1

private theorem opposite_halfEdge_of_first_second (i : DensityIndex n)
    {p q : Vertex n} {e f : VertexHalfEdge EdgeOrientation}
    (he : (p, e) = i.firstHalfEdge) (hf : some (q, f) = i.secondHalfEdge) :
    f = (!e.1, e.2) ∧ UnitHalfEdgeStep p q e := by
  cases i <;> simp only [DensityIndex.firstHalfEdge, DensityIndex.secondHalfEdge] at he hf
  all_goals try contradiction
  all_goals cases he; cases (Option.some.inj hf); exact ⟨rfl, rfl, rfl⟩

theorem UnitHalfEdgeStep.symm {p q : Vertex n} {e : VertexHalfEdge EdgeOrientation}
    (h : UnitHalfEdgeStep p q e) : UnitHalfEdgeStep q p (!e.1, e.2) := by
  rcases e with ⟨s, d⟩
  cases s <;> cases d <;> exact h

/-- Two distinct vertices reading the same index are the endpoints of a
bounded unit edge, and the slots are opposite. -/
theorem unitHalfEdgeStep_of_shared_index {p q : Vertex n} {e f : VertexHalfEdge EdgeOrientation}
    {i : DensityIndex n} (hpq : p ≠ q) (he : vertexHalfEdgeIndex p e = some i)
    (hf : vertexHalfEdgeIndex q f = some i) : f = (!e.1, e.2) ∧ UnitHalfEdgeStep p q e := by
  rcases vertexHalfEdgeIndex_eq_some_endpoints he with he' | he' <;>
    rcases vertexHalfEdgeIndex_eq_some_endpoints hf with hf' | hf'
  · exact (hpq (congrArg Prod.fst (he'.trans hf'.symm))).elim
  · exact opposite_halfEdge_of_first_second i he' hf'
  · obtain ⟨hEq, hStep⟩ := opposite_halfEdge_of_first_second i hf' he'
    exact ⟨by rw [hEq]; simp, by rw [hEq]; exact hStep.symm⟩
  · exact (hpq (congrArg Prod.fst (Option.some.inj (he'.trans hf'.symm)))).elim

end QtSelection.LR.Hive.Measure
