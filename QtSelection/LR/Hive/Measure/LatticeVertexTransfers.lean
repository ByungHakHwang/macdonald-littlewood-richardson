import QtSelection.LR.Hive.Measure.Correspondence
import QtSelection.LR.Hive.Measure.RigidVertexTransfer
import QtSelection.LR.Hive.Saturation.Flatspace.GridEdges

/-!
# Transfers on the triangular lattice

Each half-edge at a vertex reads an admissible bounded edge or outward
ray. The difference of the two readings agrees with the native oriented
flux, including at boundary vertices.
-/

namespace QtSelection.LR.Hive.Measure

open Saturation

variable {n : ℕ}

/-- The density index seen from a lattice vertex in a signed direction. -/
def vertexHalfEdgeIndex (p : Vertex n) : VertexHalfEdge EdgeOrientation → Option (DensityIndex n)
  | (true, .vertical) =>
    if hi : p.val.2.val < n then
      some (.vertical p.val.1.val p.val.2.val p.property hi)
    else some (.rayRight p.val.1.val (Nat.lt_succ_iff.mp p.val.1.isLt))
  | (false, .vertical) =>
    if hi : p.val.1.val < p.val.2.val then
      some (.vertical p.val.1.val (p.val.2.val - 1) (by omega) (by omega))
    else none
  | (true, .horizontal) =>
    if hj : p.val.1.val < p.val.2.val then
      some (.horizontal p.val.1.val p.val.2.val hj (Nat.lt_succ_iff.mp p.val.2.isLt))
    else some (.rayDiagonal p.val.2.val (Nat.lt_succ_iff.mp p.val.2.isLt))
  | (false, .horizontal) =>
    if hj : 0 < p.val.1.val then
      some (.horizontal (p.val.1.val - 1) p.val.2.val (by omega)
        (Nat.lt_succ_iff.mp p.val.2.isLt))
    else none
  | (true, .diagonal) =>
    if hj : 0 < p.val.1.val then
      some (.diagonal (p.val.1.val - 1) (p.val.2.val - 1) (by omega)
        (by omega))
    else some (.rayLeft p.val.2.val (Nat.lt_succ_iff.mp p.val.2.isLt))
  | (false, .diagonal) =>
    if hi : p.val.2.val < n then
      some (.diagonal p.val.1.val p.val.2.val p.property hi)
    else none

/-- Read the incident edge or ray, returning zero for a missing half-edge. -/
def LatticeDensities.vertexHalfEdgeWeight (d : LatticeDensities ℝ) (p : Vertex n)
    (e : VertexHalfEdge EdgeOrientation) : ℝ :=
  (vertexHalfEdgeIndex p e).elim 0 d.atIndex

theorem LatticeDensities.vertexHalfEdgeWeight_flux {d : LatticeDensities ℝ} (hd : d.Supported n)
    (p : Vertex n) (dir : EdgeOrientation) :
    d.vertexHalfEdgeWeight p (true, dir) - d.vertexHalfEdgeWeight p (false, dir) =
      match dir with
      | .vertical => d.flux₁ n p.val.1.val p.val.2.val
      | .horizontal => d.flux₂ p.val.1.val p.val.2.val
      | .diagonal => d.flux₃ p.val.1.val p.val.2.val := by
  cases dir with
  | vertical =>
    change _ - _ = d.flux₁ n p.val.1.val p.val.2.val
    have hOut : d.vertexHalfEdgeWeight p (true, .vertical) =
        d.vertical p.val.1.val p.val.2.val +
          (if p.val.2.val = n then d.rightExit p.val.1.val else 0) := by
      simp only [vertexHalfEdgeWeight, vertexHalfEdgeIndex]
      by_cases hi : p.val.2.val < n
      · simp [hi, hi.ne, atIndex]
      · have he : p.val.2.val = n := by omega
        rw [dite_eq_right hi, Option.elim_some, atIndex, ite_eq_left he,
          hd.vertical_zero p.val.1.val p.val.2.val (by omega), zero_add]
    have hIn : d.vertexHalfEdgeWeight p (false, .vertical) =
        if 0 < p.val.2.val then d.vertical p.val.1.val (p.val.2.val - 1) else 0 := by
      simp only [vertexHalfEdgeWeight, vertexHalfEdgeIndex]
      by_cases hj : p.val.1.val < p.val.2.val
      · simp [hj, Nat.zero_lt_of_lt hj, atIndex]
      · by_cases hi : 0 < p.val.2.val
        · simp [hj, hi, hd.vertical_zero p.val.1.val (p.val.2.val - 1) (by omega)]
        · simp [hj, hi]
    rw [hOut, hIn, flux₁]
  | horizontal =>
    change _ - _ = d.flux₂ p.val.1.val p.val.2.val
    have hOut : d.vertexHalfEdgeWeight p (true, .horizontal) =
        d.horizontal p.val.1.val p.val.2.val +
          (if p.val.1.val = p.val.2.val then d.diagonalExit p.val.2.val else 0) := by
      simp only [vertexHalfEdgeWeight, vertexHalfEdgeIndex]
      by_cases hj : p.val.1.val < p.val.2.val
      · simp [hj, hj.ne, atIndex]
      · have he : p.val.1.val = p.val.2.val := by omega
        rw [dite_eq_right hj, Option.elim_some, atIndex, ite_eq_left he,
          hd.horizontal_zero p.val.1.val p.val.2.val (by omega), zero_add]
    have hIn : d.vertexHalfEdgeWeight p (false, .horizontal) =
        if 0 < p.val.1.val then d.horizontal (p.val.1.val - 1) p.val.2.val else 0 := by
      simp only [vertexHalfEdgeWeight, vertexHalfEdgeIndex]
      split_ifs <;> rfl
    rw [hOut, hIn, flux₂]
  | diagonal =>
    change _ - _ = d.flux₃ p.val.1.val p.val.2.val
    have hOut : d.vertexHalfEdgeWeight p (true, .diagonal) =
        (if 0 < p.val.1.val then d.diagonal (p.val.1.val - 1) (p.val.2.val - 1) else 0) +
          (if p.val.1.val = 0 then d.leftExit p.val.2.val else 0) := by
      simp only [vertexHalfEdgeWeight, vertexHalfEdgeIndex]
      by_cases hj : 0 < p.val.1.val
      · simp [hj, hj.ne', atIndex]
      · simp [Nat.eq_zero_of_not_pos hj, atIndex]
    have hIn : d.vertexHalfEdgeWeight p (false, .diagonal) = d.diagonal p.val.1.val p.val.2.val := by
      simp only [vertexHalfEdgeWeight, vertexHalfEdgeIndex]
      split_ifs with hi
      · rfl
      · rw [Option.elim_none, hd.diagonal_zero p.val.1.val p.val.2.val (by omega)]
    rw [hOut, hIn, flux₃]

/-- The six native half-edge readings obey the local equal-flux law. -/
theorem LatticeDensities.vertexHalfEdgeWeight_balanced {d : LatticeDensities ℝ}
    (hSupported : d.Supported n) (hBalanced : d.Balanced n) (p : Vertex n) :
    VertexHalfEdge.Balanced (d.vertexHalfEdgeWeight p) := by
  intro dir other
  rw [vertexHalfEdgeWeight_flux hSupported, vertexHalfEdgeWeight_flux hSupported]
  obtain ⟨h₁, h₂⟩ := hBalanced p.val.1.val p.val.2.val p.property
    (Nat.lt_succ_iff.mp p.val.2.isLt)
  cases dir <;> cases other <;> simp only [h₁, h₂]

theorem PositiveLatticeMeasure.vertexHalfEdgeWeight_nonnegative (d : PositiveLatticeMeasure n)
    (p : Vertex n) (e : VertexHalfEdge EdgeOrientation) : 0 ≤ d.val.vertexHalfEdgeWeight p e := by
  unfold LatticeDensities.vertexHalfEdgeWeight
  cases vertexHalfEdgeIndex p e with
  | none => exact le_rfl
  | some i => exact d.property.2.2 i

end QtSelection.LR.Hive.Measure
