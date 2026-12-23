import QtSelection.LR.Hive.Measure.Planar.LatticePresentation
import QtSelection.LR.Hive.Measure.ExitMoments

/-!
# The trace identity after moving the lattice nodes

Each ray keeps its signed density. The moved coordinates need only
preserve the relevant line level along nonzero edges and the side of
every nonzero ray.
-/

namespace QtSelection.LR.Hive.Measure.LatticeDensities

open Saturation LatticePresentation

variable {n : ℕ}

/-- The new anchors of the three families of nonzero outward rays. -/
def MovedBoundary (D : LatticeDensities ℝ) (x : Vertex n → ℝ × ℝ) (s : ℝ) : Prop :=
  (∀ k : Fin (n + 1), D.rightExit k.val ≠ 0 → (x (Vertex.right n k)).2 = s) ∧
  (∀ k : Fin (n + 1), D.diagonalExit k.val ≠ 0 →
    (x (Vertex.diagonal n k)).1 = (x (Vertex.diagonal n k)).2) ∧
  (∀ k : Fin (n + 1), D.leftExit k.val ≠ 0 → (x (Vertex.left n k)).1 = 0)

/-- The three moved oriented exit moments give the new side length
times the weight, including for signed lattice densities. -/
theorem moved_trace (D : LatticeDensities ℝ) (hSupported : D.Supported n)
    (hBalanced : D.Balanced n) (x : Vertex n → ℝ × ℝ) (s : ℝ)
    (hEdge : ∀ e : Edge n, edgeWeight D e ≠ 0 →
      lineCoordinate e.val.1 (x (edgeSource e)) = lineCoordinate e.val.1 (x (edgeTarget e)))
    (hBoundary : D.MovedBoundary x s) :
    (∑ k : Fin (n + 1), (x (Vertex.right n k)).1 * D.rightExit k.val) +
      (∑ k : Fin (n + 1), (s - (x (Vertex.diagonal n k)).1) * D.diagonalExit k.val) +
      (∑ k : Fin (n + 1), (x (Vertex.left n k)).2 * D.leftExit k.val) =
        s * D.weight n := by
  have hV := sum_weighted_nativeFlux_eq_sum_weighted_rays D hSupported .vertical (fun v ↦ (x v).1)
    (fun e he hw ↦ by
      have h := hEdge e hw
      rw [he] at h
      exact h)
  have hH := sum_weighted_nativeFlux_eq_sum_weighted_rays D hSupported .horizontal (fun v ↦ s - (x v).2)
    (fun e he hw ↦ by
      have h := hEdge e hw
      rw [he] at h
      exact congrArg (fun r : ℝ ↦ s - r) h)
  have hD := sum_weighted_nativeFlux_eq_sum_weighted_rays D hSupported .diagonal
    (fun v ↦ (x v).2 - (x v).1)
    (fun e he hw ↦ by
      have h := hEdge e hw
      rw [he] at h
      exact h)
  have hTotal : (∑ v : Vertex n, nativeFlux D .vertical v) =
      ∑ v : Vertex n, outwardRay D .vertical v := by
    simpa only [one_mul] using
      sum_weighted_nativeFlux_eq_sum_weighted_rays D hSupported .vertical (fun _ : Vertex n ↦ 1)
        (fun _ _ _ ↦ rfl)
  have hTrace :
      (∑ v : Vertex n, (x v).1 * outwardRay D .vertical v) +
      (∑ v : Vertex n, (s - (x v).2) * outwardRay D .horizontal v) +
      (∑ v : Vertex n, ((x v).2 - (x v).1) * outwardRay D .diagonal v) =
        s * ∑ v : Vertex n, outwardRay D .vertical v := by
    rw [← hV, ← hH, ← hD, ← hTotal, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    have hBal : nativeFlux D .vertical v = nativeFlux D .horizontal v ∧
        nativeFlux D .horizontal v = nativeFlux D .diagonal v :=
      hBalanced _ _ v.property (Nat.le_of_lt_succ v.val.2.isLt)
    rw [← hBal.2, ← hBal.1]
    ring
  have hTotRead :
      (∑ v : Vertex n, outwardRay D .vertical v) = ∑ k : Fin (n + 1), D.rightExit k.val := by
    simpa only [one_mul, PlanarPresentation.exitArray] using
      sum_weighted_outwardRay D .vertical (fun _ : Vertex n ↦ 1)
  have hWeight : (∑ k : Fin (n + 1), D.rightExit k.val) = D.weight n := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ D.rightExit (i + 1))]
    exact (D.weight_eq_total_exit_densities hSupported hBalanced).2.1
  rw [sum_weighted_outwardRay D .vertical (fun v ↦ (x v).1),
    sum_weighted_outwardRay D .horizontal (fun v ↦ s - (x v).2),
    sum_weighted_outwardRay D .diagonal (fun v ↦ (x v).2 - (x v).1), hTotRead, hWeight] at hTrace
  simp only [rayVertex, PlanarPresentation.exitArray] at hTrace
  have hHorus :
      (∑ k : Fin (n + 1), (s - (x (Vertex.diagonal n k)).1) * D.diagonalExit k.val) =
        ∑ k : Fin (n + 1), (s - (x (Vertex.diagonal n k)).2) * D.diagonalExit k.val := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : D.diagonalExit k.val = 0
    · simp [hk]
    · rw [hBoundary.2.1 k hk]
  have hDiag :
      (∑ k : Fin (n + 1), (x (Vertex.left n k)).2 * D.leftExit k.val) =
        ∑ k : Fin (n + 1), ((x (Vertex.left n k)).2 - (x (Vertex.left n k)).1) * D.leftExit k.val := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : D.leftExit k.val = 0
    · simp [hk]
    · rw [hBoundary.2.2 k hk, sub_zero]
  rw [hHorus, hDiag]
  exact hTrace

end QtSelection.LR.Hive.Measure.LatticeDensities
