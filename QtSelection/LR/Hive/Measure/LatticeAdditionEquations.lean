import QtSelection.LR.Hive.Measure.LatticeRootEdges
import QtSelection.LR.Hive.Measure.RigidVertexEquations

/-!
# Addition equations for a lattice transfer system

The local copies and additions act on the native indices of the measure.
When every vertex has a zero half-edge, assignments obeying those
equations and vanishing off the support are balanced lattice measures.
-/

namespace QtSelection.LR.Hive.Measure

open Saturation

variable {n : ℕ}

private theorem reading_eq_of_index (d : LatticeDensities ℝ) {p : Vertex n}
    {e : VertexHalfEdge EdgeOrientation} {i : DensityIndex n}
    (h : vertexHalfEdgeIndex p e = some i) : d.vertexHalfEdgeWeight p e = d.atIndex i := by
  rw [LatticeDensities.vertexHalfEdgeWeight, h]
  rfl

private theorem index_exists_of_reading_pos (d : LatticeDensities ℝ) {p : Vertex n}
    {e : VertexHalfEdge EdgeOrientation} (h : 0 < d.vertexHalfEdgeWeight p e) :
    ∃ i, vertexHalfEdgeIndex p e = some i ∧ 0 < d.atIndex i := by
  cases he : vertexHalfEdgeIndex p e with
  | none => simp only [LatticeDensities.vertexHalfEdgeWeight, he, Option.elim_none, lt_irrefl] at h
  | some i => exact ⟨i, rfl, (reading_eq_of_index d he) ▸ h⟩

namespace PositiveLatticeMeasure

/-- A positive two-input equation arising from transfers at a common vertex. -/
def LocalAddition (m : PositiveLatticeMeasure n) (i j k : DensityIndex n) : Prop :=
  0 < m.val.atIndex i ∧ 0 < m.val.atIndex j ∧ m.val.atIndex k = m.val.atIndex i + m.val.atIndex j ∧
    ∃ (p : Vertex n) (e g f : VertexHalfEdge EdgeOrientation),
      vertexHalfEdgeIndex p e = some i ∧ vertexHalfEdgeIndex p g = some j ∧
      vertexHalfEdgeIndex p f = some k ∧
      VertexHalfEdge.Transfers (m.val.vertexHalfEdgeWeight p) e f ∧
      VertexHalfEdge.Transfers (m.val.vertexHalfEdgeWeight p) g f ∧ e.1 ≠ g.1 ∧ e.2 ≠ g.2

theorem LocalAddition.transfers {m : PositiveLatticeMeasure n} {i j k : DensityIndex n}
    (h : m.LocalAddition i j k) : m.TransfersTo i k ∧ m.TransfersTo j k := by
  rcases h with ⟨hi, hj, _, p, e, g, f, he, hg, hf, hi', hj', _, _⟩
  exact ⟨⟨hi, p, e, f, he, hf, hi'⟩, ⟨hj, p, g, f, hg, hf, hj'⟩⟩

theorem LocalAddition.weight_lt {m : PositiveLatticeMeasure n} {i j k : DensityIndex n}
    (h : m.LocalAddition i j k) : m.val.atIndex i < m.val.atIndex k ∧
      m.val.atIndex j < m.val.atIndex k := by
  obtain ⟨hi, hj, hSum, _⟩ := h
  constructor <;> linarith only [hi, hj, hSum]

/-- Every strict transfer comes from a two-input equation at its vertex. -/
theorem exists_localAddition_of_strict_transfer {m : PositiveLatticeMeasure n} {i k : DensityIndex n}
    (h : m.TransfersTo i k) (hLt : m.val.atIndex i < m.val.atIndex k) :
    ∃ j, m.LocalAddition i j k := by
  obtain ⟨hi, p, e, f, he, hf, hTransfer⟩ := h
  obtain ⟨g, hg, hSign, hDir, hSum⟩ := hTransfer.exists_additive_predecessor
    (LatticeDensities.vertexHalfEdgeWeight_balanced m.property.1 m.property.2.1 p)
  rw [reading_eq_of_index m.val he, reading_eq_of_index m.val hf] at hSum
  have hPos : 0 < m.val.vertexHalfEdgeWeight p g := by linarith only [hLt, hSum]
  obtain ⟨j, hj, hjPos⟩ := index_exists_of_reading_pos m.val hPos
  rw [reading_eq_of_index m.val hj] at hSum
  exact ⟨j, hi, hjPos, hSum, p, e, g, f, he, hj, hf, hTransfer, hg,
    Ne.symm hSign, Ne.symm hDir⟩

/-- The unordered pair of input transfer classes is determined by the
output transfer class of a local addition. -/
def HasUniquePredecessorClasses (m : PositiveLatticeMeasure n) : Prop :=
  ∀ {i j k i' j' k'}, m.LocalAddition i j k → m.LocalAddition i' j' k' →
    m.Reaches k k' → m.Reaches k' k →
    ((m.Reaches i i' ∧ m.Reaches i' i) ∧ (m.Reaches j j' ∧ m.Reaches j' j)) ∨
    ((m.Reaches i j' ∧ m.Reaches j' i) ∧ (m.Reaches j i' ∧ m.Reaches i' j))

end PositiveLatticeMeasure

private def LatticeDensities.fromIndexVector (v : DensityIndex n → ℝ) : LatticeDensities ℝ where
  vertical j i := if h : j ≤ i ∧ i < n then v (.vertical j i h.1 h.2) else 0
  horizontal j i := if h : j < i ∧ i ≤ n then v (.horizontal j i h.1 h.2) else 0
  diagonal j i := if h : j ≤ i ∧ i < n then v (.diagonal j i h.1 h.2) else 0
  leftExit i := if h : i ≤ n then v (.rayLeft i h) else 0
  rightExit i := if h : i ≤ n then v (.rayRight i h) else 0
  diagonalExit i := if h : i ≤ n then v (.rayDiagonal i h) else 0

private theorem LatticeDensities.atIndex_fromIndexVector (v : DensityIndex n → ℝ) :
    (LatticeDensities.fromIndexVector v).atIndex = v := by
  funext i
  cases i <;> simp_all [LatticeDensities.atIndex, LatticeDensities.fromIndexVector]

private theorem LatticeDensities.supported_fromIndexVector {v : DensityIndex n → ℝ}
    (hOrigin : v (.rayDiagonal 0 (Nat.zero_le n)) = 0) :
    (LatticeDensities.fromIndexVector v).Supported n := by
  constructor
  · intro j i h
    simp [LatticeDensities.fromIndexVector, h]
  · intro j i h
    simp [LatticeDensities.fromIndexVector, h]
  · intro j i h
    simp [LatticeDensities.fromIndexVector, h]
  · intro i h
    simp [LatticeDensities.fromIndexVector, h.not_ge]
  · intro i h
    simp [LatticeDensities.fromIndexVector, h.not_ge]
  · intro i h
    simp [LatticeDensities.fromIndexVector, h.not_ge]
  · simp [LatticeDensities.fromIndexVector, hOrigin]

/-- Index weights assemble into a positive balanced measure when they
vanish outside the base support and satisfy its local transfer equations. -/
theorem PositiveLatticeMeasure.exists_measure_of_copy_and_addition (m : PositiveLatticeMeasure n)
    (hMissing : ∀ p : Vertex n, ∃ e, m.val.vertexHalfEdgeWeight p e = 0)
    (v : DensityIndex n → ℝ) (hPos : ∀ i, 0 ≤ v i)
    (hZero : ∀ i, m.val.atIndex i = 0 → v i = 0)
    (hCopy : ∀ i k, m.TransfersTo i k → m.val.atIndex i = m.val.atIndex k → v i = v k)
    (hAdd : ∀ i j k, m.LocalAddition i j k → v k = v i + v j) :
    ∃ d : PositiveLatticeMeasure n, d.val.atIndex = v := by
  let d := LatticeDensities.fromIndexVector v
  have hIdx : d.atIndex = v := LatticeDensities.atIndex_fromIndexVector v
  have hSupported : d.Supported n := LatticeDensities.supported_fromIndexVector
    (hZero (.rayDiagonal 0 (Nat.zero_le n)) m.property.1.diagonalExit_origin)
  have hBalance (p : Vertex n) : VertexHalfEdge.Balanced (d.vertexHalfEdgeWeight p) := by
    have hLocalZero (e : VertexHalfEdge EdgeOrientation) (h : m.val.vertexHalfEdgeWeight p e = 0) :
        d.vertexHalfEdgeWeight p e = 0 := by
      cases he : vertexHalfEdgeIndex p e with
      | none => simp only [LatticeDensities.vertexHalfEdgeWeight, he, Option.elim_none]
      | some i =>
        rw [reading_eq_of_index m.val he] at h
        rw [reading_eq_of_index d he, hIdx]
        exact hZero _ h
    apply VertexHalfEdge.balanced_of_transfer_equations
      (LatticeDensities.vertexHalfEdgeWeight_balanced m.property.1 m.property.2.1 p)
      (m.vertexHalfEdgeWeight_nonnegative p) hLocalZero (hMissing p)
    · intro e f hTransfer hEq
      rcases (m.vertexHalfEdgeWeight_nonnegative p e).eq_or_lt with h₀ | hePos
      · rw [hLocalZero _ h₀.symm, hLocalZero _ (hEq.symm.trans h₀.symm)]
      · obtain ⟨i, hi, hiPos⟩ := index_exists_of_reading_pos m.val hePos
        obtain ⟨k, hk, _⟩ := index_exists_of_reading_pos m.val (hEq ▸ hePos)
        rw [reading_eq_of_index m.val hi, reading_eq_of_index m.val hk] at hEq
        rw [reading_eq_of_index d hi, reading_eq_of_index d hk, hIdx]
        exact hCopy _ _ ⟨hiPos, p, e, f, hi, hk, hTransfer⟩ hEq
    · intro e g f heT hgT hSign hDir hePos hgPos hSum
      have hfPos := hSum.symm ▸ add_pos hePos hgPos
      obtain ⟨i, hi, hiPos⟩ := index_exists_of_reading_pos m.val hePos
      obtain ⟨j, hj, hjPos⟩ := index_exists_of_reading_pos m.val hgPos
      obtain ⟨k, hk, _⟩ := index_exists_of_reading_pos m.val hfPos
      rw [reading_eq_of_index m.val hi, reading_eq_of_index m.val hj, reading_eq_of_index m.val hk] at hSum
      rw [reading_eq_of_index d hi, reading_eq_of_index d hj, reading_eq_of_index d hk, hIdx]
      exact hAdd _ _ _ ⟨hiPos, hjPos, hSum, p, e, g, f, hi, hj, hk, heT, hgT, hSign, hDir⟩
  have hd : d.Balanced n := by
    intro j i hji hi
    let p := Vertex.chart n j i hji hi
    have h₁ := hBalance p .vertical .horizontal
    have h₂ := hBalance p .horizontal .diagonal
    rw [LatticeDensities.vertexHalfEdgeWeight_flux hSupported,
      LatticeDensities.vertexHalfEdgeWeight_flux hSupported] at h₁ h₂
    exact ⟨h₁, h₂⟩
  exact ⟨⟨d, hSupported, hd, fun i ↦ hIdx.symm ▸ hPos i⟩, hIdx⟩

end QtSelection.LR.Hive.Measure
