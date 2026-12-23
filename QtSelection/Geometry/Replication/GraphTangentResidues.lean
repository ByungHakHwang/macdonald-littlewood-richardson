import QtSelection.Geometry.Replication.GraphTangentCommutator

/-!
# All horizontal residues for homogeneous graph tangent lifts
-/

noncomputable section

universe u

namespace QtSelection.Geometry.Replication

open MonomialTangent MvPolynomial

variable (K : Type u) [Field K] [CharZero K] {n m N : ℕ}
variable (D : Role → YoungDiagram) (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes D n m)

/-- Every horizontal residue of an actual homogeneous graph tangent lifts
to the graph at the stretched monomial triple. -/
theorem GlobalGraphTangentLifts.horizontalResidue (hN : 0 < N) (r : Fin N) (u v : ℤ)
    {φ : DiagramTangentFamily K D} (hφ : GlobalGraphTangentLifts K D hn hm h φ)
    (hHom : φ ∈ tangentFamilySector K D u v) :
    GlobalGraphTangentLifts K (fun j ↦ stretch N (D j)) (Nat.mul_pos hN hn) (Nat.mul_pos hN hm)
      (h.stretch N) (tangentFamilyResidueEquiv K D hN (Pi.single r φ)) := by
  let D' : Role → YoungDiagram := fun j ↦ stretch N (D j)
  let r₀ : Fin N := ⟨0, hN⟩
  have hPull (j : Role) :
      tangentFamilyPullback K D hN φ j ∈ homogeneousSector K (D' j) ((N : ℤ) * u) v := by
    change tangentPullback K (D j) hN (φ j) ∈ _
    simpa [tangentResidueEquiv_single, r₀] using
      (tangentResidueEquiv_single_mem_homogeneousSector K (D j) hN r₀ u v (φ j)).mpr
        ((mem_tangentFamilySector K D u v φ).mp hHom j)
  have hp := GlobalGraphTangentLifts.horizontal K D hn hm h hN hφ
  have hr := GlobalGraphTangentLifts.horizontalMultiple K D' (Nat.mul_pos hN hn) (Nat.mul_pos hN hm)
    (h.stretch N) r.val ((N : ℤ) * u) v hp hPull
  rw [tangentFamilyResidueEquiv_single]
  exact hr

end QtSelection.Geometry.Replication
