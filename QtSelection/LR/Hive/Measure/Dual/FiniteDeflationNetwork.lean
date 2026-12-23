import QtSelection.LR.Hive.Measure.Dual.GridPlacement
import QtSelection.LR.Hive.Measure.Dual.GeometricBoundaryWordSwap

/-!
# The finite unreflected deflation network

Each positive-length segment has unit density. The boundary nodes carry
unit rays in the three outward deflated directions. Nodes at the same
geometric point contribute to the same flux, including at the corners.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation

/-- Coordinate along the corresponding side, measured from A, B, or C. -/
def dualRayCoordinate (width : ℝ) (d : EdgeOrientation) (p : ℝ × ℝ) : ℝ :=
  match d with
  | .vertical => p.2
  | .horizontal => p.1
  | .diagonal => width - p.1

/-- The unreflected outward ray starts on its assigned side. -/
def DualRayAnchored (width : ℝ) (d : EdgeOrientation) (p : ℝ × ℝ) : Prop :=
  match d with
  | .vertical => p.1 = 0
  | .horizontal => p.2 = width
  | .diagonal => p.1 = p.2

/-- A finite geometric network realizing the raw deflation incidence.
Coincident nodes and zero displacements are allowed in the indexing;
only positive-length segments contribute to the associated measure. -/
structure FiniteDeflationNetwork (n : ℕ) (width : ℝ) where
  point : DualNode n → ℝ × ℝ
  inside v : InTriangle width (point v)
  length : GridEdge n → ℝ
  length_nonneg e : 0 ≤ length e
  displacement e :
    point (dualTarget e) - point (dualSource e) = length e • dualBoundaryVector e.orientation
  ray_anchor (d : EdgeOrientation) (k : Fin n) :
    DualRayAnchored width d (point (.inr (boundaryGridEdge d k)))

namespace FiniteDeflationNetwork

variable {n : ℕ} {width : ℝ} (N : FiniteDeflationNetwork n width)

private noncomputable def nodesAt (x : ℝ × ℝ) : Finset (DualNode n) :=
  open Classical in Finset.univ.filter fun v ↦ N.point v = x

/-- The outgoing minus incoming density in one family at a geometric
point. Summation groups exactly the nodes that share that position. -/
noncomputable def fluxAt (d : EdgeOrientation) (x : ℝ × ℝ) : ℝ :=
  open Classical in
  (∑ v ∈ N.nodesAt x, rawDualRay d v) +
    ∑ e : GridEdge n, if e.orientation = d ∧ 0 < N.length e then
      (if N.point (dualSource e) = x then 1 else 0) -
        (if N.point (dualTarget e) = x then 1 else 0)
    else 0

/-- Balance is equality of all three directional fluxes at every point. -/
def Balanced : Prop :=
  ∀ x d e, N.fluxAt d x = N.fluxAt e x

open Classical in
private theorem sum_deflation_endpoints (d : EdgeOrientation) (x : ℝ × ℝ)
    (endpoint : GridEdge n → DualNode n) :
    (∑ v ∈ N.nodesAt x, ∑ e : GridEdge n,
      if e.orientation = d ∧ endpoint e = v then (1 : ℝ) else 0) =
    ∑ e : GridEdge n, if e.orientation = d then (if N.point (endpoint e) = x then 1 else 0) else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e.orientation = d
  · simp only [he, true_and, ite_true, Finset.sum_ite_eq, nodesAt, Finset.mem_filter,
      Finset.mem_univ]
  · simp [he]

private theorem fluxAt_eq_sum_raw (d : EdgeOrientation) (x : ℝ × ℝ) :
    N.fluxAt d x = ∑ v ∈ N.nodesAt x, rawDualFlux d v := by
  classical
  unfold fluxAt rawDualFlux
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, N.sum_deflation_endpoints,
    N.sum_deflation_endpoints, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  by_cases hd : e.orientation = d
  · by_cases hp : 0 < N.length e
    · simp [hd, hp]
    · have hz : N.length e = 0 := le_antisymm (le_of_not_gt hp) (N.length_nonneg e)
      have he := N.displacement e
      rw [hz, zero_smul] at he
      simp [hd, hp, sub_eq_zero.mp he]
  · simp [hd]

/-- The finite network is balanced, since deleting a zero-length segment
cancels two terms at the very same geometric point. -/
theorem balanced : N.Balanced := by
  intro x d e
  rw [N.fluxAt_eq_sum_raw, N.fluxAt_eq_sum_raw]
  exact Finset.sum_congr rfl fun v _ ↦ (rawDualFlux_eq d v).trans (rawDualFlux_eq e v).symm

/-- The exit density is the number of unit rays at the indicated point of
the side. On CA the primal boundary enumeration runs in reverse. -/
noncomputable def exitDensity (d : EdgeOrientation) (x : ℝ) : ℕ :=
  open Classical in
  (List.ofFn fun k : Fin n ↦ dualRayCoordinate width d
    (N.point (.inr (boundaryGridEdge d (if d = .diagonal then k.rev else k))))).count x

end FiniteDeflationNetwork

end QtSelection.LR.Hive.Measure.Inflation
