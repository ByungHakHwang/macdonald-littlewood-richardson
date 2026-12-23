import QtSelection.LR.Hive.Measure.LatticeAdditionEquations
import QtSelection.LR.Hive.Measure.LatticeHalfEdgeEndpoints

/-!
# Uniqueness of the predecessor pair at one vertex

One input of a two-input transfer is the opposite half-edge of the
output. All choices for the other input are equivalent because they
have the same sign and missing opposites at the same vertex.
-/

namespace QtSelection.LR.Hive.Measure.VertexHalfEdge

variable {ι : Type*}

private theorem source_eq_opposite_of_sign_ne {w : VertexHalfEdge ι → ℝ} {e f : VertexHalfEdge ι}
    (h : Transfers w e f) (hSign : e.1 ≠ f.1) : e = (!f.1, f.2) := by
  rcases h with ⟨he, _⟩ | ⟨_, hDir, _⟩
  · exact (hSign he).elim
  · have hNot (a b : Bool) (hne : a ≠ b) : a = !b := by cases a <;> cases b <;> simp_all
    exact Prod.ext (hNot _ _ hSign) hDir

private theorem opposite_missing_of_sign_eq {w : VertexHalfEdge ι → ℝ} {e f : VertexHalfEdge ι}
    (h : Transfers w e f) (hSign : e.1 = f.1) : w (!e.1, e.2) = 0 := by
  rcases h with ⟨_, _, hZero⟩ | ⟨hne, _⟩
  · exact hZero
  · exact (hne hSign).elim

private theorem ordered_predecessor_pair {w : VertexHalfEdge ι → ℝ} {e g f : VertexHalfEdge ι}
    (he : Transfers w e f) (hg : Transfers w g f) (hSign : e.1 ≠ g.1) :
    (e = (!f.1, f.2) ∧ g.1 = f.1 ∧ w (!g.1, g.2) = 0) ∨
    (g = (!f.1, f.2) ∧ e.1 = f.1 ∧ w (!e.1, e.2) = 0) := by
  by_cases heSign : e.1 = f.1
  · have hgSign : g.1 ≠ f.1 := fun h ↦ hSign (heSign.trans h.symm)
    exact Or.inr ⟨source_eq_opposite_of_sign_ne hg hgSign, heSign, opposite_missing_of_sign_eq he heSign⟩
  · have hBoth (a b c : Bool) (hab : a ≠ b) (hac : a ≠ c) : b = c := by
      cases a <;> cases b <;> cases c <;> simp_all
    have hgSign := hBoth _ _ _ hSign heSign
    exact Or.inl ⟨source_eq_opposite_of_sign_ne he heSign, hgSign, opposite_missing_of_sign_eq hg hgSign⟩

private theorem transfers_both_of_same_sign_of_missing_opposites {w : VertexHalfEdge ι → ℝ}
    {e g : VertexHalfEdge ι} (he : w (!e.1, e.2) = 0) (hg : w (!g.1, g.2) = 0)
    (hSign : e.1 = g.1) : e = g ∨ (Transfers w e g ∧ Transfers w g e) := by
  by_cases hDir : e.2 = g.2
  · exact Or.inl (Prod.ext hSign hDir)
  · exact Or.inr ⟨Or.inl ⟨hSign, hDir, he⟩, Or.inl ⟨hSign.symm, Ne.symm hDir, hg⟩⟩

/-- Two opposite-sign input pairs at a fixed output half-edge have
the same inputs up to order and reversible transfers at that vertex. -/
theorem predecessor_pairs_equivalent {w : VertexHalfEdge ι → ℝ}
    {e g e' g' f : VertexHalfEdge ι} (he : Transfers w e f) (hg : Transfers w g f)
    (he' : Transfers w e' f) (hg' : Transfers w g' f) (hSign : e.1 ≠ g.1) (hSign' : e'.1 ≠ g'.1) :
    ((e = e' ∨ Transfers w e e' ∧ Transfers w e' e) ∧
      (g = g' ∨ Transfers w g g' ∧ Transfers w g' g)) ∨
      ((e = g' ∨ Transfers w e g' ∧ Transfers w g' e) ∧
        (g = e' ∨ Transfers w g e' ∧ Transfers w e' g)) := by
  rcases ordered_predecessor_pair he hg hSign with ⟨heq, hgSign, hgm⟩ | ⟨hgq, heSign, hem⟩ <;>
    rcases ordered_predecessor_pair he' hg' hSign' with ⟨heq', hgSign', hgm'⟩ | ⟨hgq', heSign', hem'⟩
  · exact Or.inl ⟨Or.inl (heq.trans heq'.symm),
      transfers_both_of_same_sign_of_missing_opposites hgm hgm' (hgSign.trans hgSign'.symm)⟩
  · exact Or.inr ⟨Or.inl (heq.trans hgq'.symm),
      transfers_both_of_same_sign_of_missing_opposites hgm hem' (hgSign.trans heSign'.symm)⟩
  · exact Or.inr ⟨transfers_both_of_same_sign_of_missing_opposites hem hgm' (heSign.trans hgSign'.symm),
      Or.inl (hgq.trans heq'.symm)⟩
  · exact Or.inl ⟨transfers_both_of_same_sign_of_missing_opposites hem hem' (heSign.trans heSign'.symm),
      Or.inl (hgq.trans hgq'.symm)⟩

private theorem same_sign_positive_of_missing_opposite {w : VertexHalfEdge ι → ℝ}
    (hBalance : Balanced w) (hNonneg : ∀ e, 0 ≤ w e) {e : VertexHalfEdge ι}
    (hPos : 0 < w e) (hZero : w (!e.1, e.2) = 0) (i : ι) : 0 < w (e.1, i) := by
  rcases e with ⟨s, j⟩
  have hOther := hNonneg (!s, i)
  have hFlux := hBalance i j
  cases s <;> simp only [Bool.not_true, Bool.not_false] at hZero hOther ⊢ <;>
    linarith only [hPos, hZero, hOther, hFlux]

/-- At an addition, the opposite of the output and every half-edge of
the output sign have positive density. -/
theorem addition_target_positive {w : VertexHalfEdge ι → ℝ} (hBalance : Balanced w)
    (hNonneg : ∀ e, 0 ≤ w e) {e g f : VertexHalfEdge ι}
    (he : Transfers w e f) (hg : Transfers w g f) (hSign : e.1 ≠ g.1)
    (hePos : 0 < w e) (hgPos : 0 < w g) :
    0 < w (!f.1, f.2) ∧ ∀ i, 0 < w (f.1, i) := by
  rcases ordered_predecessor_pair he hg hSign with ⟨heq, hgSign, hgm⟩ | ⟨hgq, heSign, hem⟩
  · exact ⟨heq ▸ hePos, fun i ↦ hgSign ▸ same_sign_positive_of_missing_opposite hBalance hNonneg hgPos hgm i⟩
  · exact ⟨hgq ▸ hgPos, fun i ↦ heSign ▸ same_sign_positive_of_missing_opposite hBalance hNonneg hePos hem i⟩

/-- No transfer can start at an addition's output at that same vertex. -/
theorem not_transfers_from_addition_target {w : VertexHalfEdge ι → ℝ}
    (hBalance : Balanced w) (hNonneg : ∀ e, 0 ≤ w e) {e g f a : VertexHalfEdge ι}
    (he : Transfers w e f) (hg : Transfers w g f) (hSign : e.1 ≠ g.1)
    (hePos : 0 < w e) (hgPos : 0 < w g) : ¬ Transfers w f a := by
  obtain ⟨hOpposite, hSame⟩ := addition_target_positive hBalance hNonneg he hg hSign hePos hgPos
  rintro (⟨_, _, hZero⟩ | ⟨_, _, i, _, hZero⟩)
  · exact hOpposite.ne' hZero
  · exact (hSame i).ne' hZero

end QtSelection.LR.Hive.Measure.VertexHalfEdge

namespace QtSelection.LR.Hive.Measure.PositiveLatticeMeasure

open Saturation

variable {n : ℕ}

private theorem reaches_both_of_halfEdges_eq_or_transfers (m : PositiveLatticeMeasure n)
    {p : Vertex n} {e f : VertexHalfEdge EdgeOrientation} {i k : DensityIndex n}
    (he : vertexHalfEdgeIndex p e = some i) (hf : vertexHalfEdgeIndex p f = some k)
    (hi : 0 < m.val.atIndex i) (hk : 0 < m.val.atIndex k)
    (h : e = f ∨ (VertexHalfEdge.Transfers (m.val.vertexHalfEdgeWeight p) e f ∧
      VertexHalfEdge.Transfers (m.val.vertexHalfEdgeWeight p) f e)) :
    m.Reaches i k ∧ m.Reaches k i := by
  rcases h with rfl | ⟨hForward, hBack⟩
  · obtain rfl := Option.some.inj (he.symm.trans hf)
    exact ⟨.refl, .refl⟩
  · exact ⟨.single ⟨hi, p, e, f, he, hf, hForward⟩, .single ⟨hk, p, f, e, hf, he, hBack⟩⟩

/-- Two addition witnesses for one target at one vertex have equivalent
predecessor indices, up to exchanging the two inputs. -/
theorem predecessor_classes_unique_at_same_vertex (m : PositiveLatticeMeasure n)
    (p : Vertex n) {i j i' j' k : DensityIndex n}
    {e g f e' g' f' : VertexHalfEdge EdgeOrientation}
    (hIdx : vertexHalfEdgeIndex p e = some i ∧ vertexHalfEdgeIndex p g = some j ∧
      vertexHalfEdgeIndex p f = some k)
    (hIdx' : vertexHalfEdgeIndex p e' = some i' ∧ vertexHalfEdgeIndex p g' = some j' ∧
      vertexHalfEdgeIndex p f' = some k)
    (hPos : 0 < m.val.atIndex i ∧ 0 < m.val.atIndex j)
    (hPos' : 0 < m.val.atIndex i' ∧ 0 < m.val.atIndex j')
    (hTurn : VertexHalfEdge.Transfers (m.val.vertexHalfEdgeWeight p) e f ∧
      VertexHalfEdge.Transfers (m.val.vertexHalfEdgeWeight p) g f ∧ e.1 ≠ g.1)
    (hTurn' : VertexHalfEdge.Transfers (m.val.vertexHalfEdgeWeight p) e' f' ∧
      VertexHalfEdge.Transfers (m.val.vertexHalfEdgeWeight p) g' f' ∧ e'.1 ≠ g'.1) :
    ((m.Reaches i i' ∧ m.Reaches i' i) ∧ (m.Reaches j j' ∧ m.Reaches j' j)) ∨
      ((m.Reaches i j' ∧ m.Reaches j' i) ∧ (m.Reaches j i' ∧ m.Reaches i' j)) := by
  obtain rfl := vertexHalfEdgeIndex_eq_of_same_vertex hIdx.2.2 hIdx'.2.2
  rcases VertexHalfEdge.predecessor_pairs_equivalent hTurn.1 hTurn.2.1 hTurn'.1 hTurn'.2.1
    hTurn.2.2 hTurn'.2.2 with ⟨hFirst, hSecond⟩ | ⟨hFirst, hSecond⟩
  · exact Or.inl ⟨reaches_both_of_halfEdges_eq_or_transfers m hIdx.1 hIdx'.1 hPos.1 hPos'.1 hFirst,
      reaches_both_of_halfEdges_eq_or_transfers m hIdx.2.1 hIdx'.2.1 hPos.2 hPos'.2 hSecond⟩
  · exact Or.inr ⟨reaches_both_of_halfEdges_eq_or_transfers m hIdx.1 hIdx'.2.1 hPos.1 hPos'.2 hFirst,
      reaches_both_of_halfEdges_eq_or_transfers m hIdx.2.1 hIdx'.1 hPos.2 hPos'.1 hSecond⟩

end QtSelection.LR.Hive.Measure.PositiveLatticeMeasure
