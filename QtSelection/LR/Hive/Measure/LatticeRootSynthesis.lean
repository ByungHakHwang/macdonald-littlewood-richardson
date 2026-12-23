import QtSelection.LR.Hive.Measure.BinaryPredecessorQuotient
import QtSelection.LR.Hive.Measure.LatticeAdditionEquations
import QtSelection.LR.Hive.Measure.OutputRankExtremalCount
import QtSelection.LR.Hive.Measure.RigidVertexMissing

/-!
# Constructing a root-descendant measure by addition

Modulo reversible transfers, each strict transfer adds two positive
weights. A unique predecessor pair in each class gives a well-founded
recursion for the component rooted at one class.
-/

namespace QtSelection.LR.Hive.Measure

open Saturation Inflation

variable {n : ℕ}

/-- For a lattice measure with a missing half-edge at each vertex, the
uniqueness of predecessor classes suffices to realize root supports. -/
theorem PositiveLatticeMeasure.rootDescendantsRealizable_of_uniquePredecessorClasses
    (m : PositiveLatticeMeasure n)
    (hMissing : ∀ p : Vertex n, ∃ e, m.val.vertexHalfEdgeWeight p e = 0)
    (hUnique : m.HasUniquePredecessorClasses) : m.RootDescendantsRealizable := by
  intro root hRoot
  have hStrict : ∀ {i k}, m.TransfersTo i k → m.val.atIndex i < m.val.atIndex k →
      BinaryPredecessor m.LocalAddition i k := by
    intro i k hStep hLt
    obtain ⟨j, hAdd⟩ := exists_localAddition_of_strict_transfer hStep hLt
    exact ⟨j, Or.inl hAdd⟩
  have hPair : ∀ {i j k i' j' k'}, m.LocalAddition i j k → m.LocalAddition i' j' k' →
      MutuallyReachable m.TransfersTo k k' →
      (MutuallyReachable m.TransfersTo i i' ∧ MutuallyReachable m.TransfersTo j j') ∨
        (MutuallyReachable m.TransfersTo i j' ∧ MutuallyReachable m.TransfersTo j i') :=
    fun h₁ h₂ hk ↦ hUnique h₁ h₂ hk.1 hk.2
  obtain ⟨v, hPos, _, hCopy, hAdd, hReach⟩ := exists_binaryPredecessor_quotient_realization
    m.val.atIndex m.TransfersTo m.LocalAddition root weight_le_of_transfersTo reverse_transfersTo_of_eq
    hStrict LocalAddition.weight_lt LocalAddition.transfers hPair (fun h ↦ hRoot.2 _ h)
  have hZero (i : DensityIndex n) (hi : m.val.atIndex i = 0) : v i = 0 := by
    refine le_antisymm (le_of_not_gt ?_) (hPos i)
    intro hp
    have hLe := weight_le_of_reaches ((hReach i).mp hp)
    exact (hRoot.1.trans_le hLe).ne' hi
  obtain ⟨d, hd⟩ := m.exists_measure_of_copy_and_addition hMissing v hPos hZero
    (fun _ _ ↦ hCopy) (fun _ _ _ ↦ hAdd)
  refine ⟨d, Set.ext fun i ↦ ?_⟩
  change d.val.atIndex i ≠ 0 ↔ m.Reaches root i
  rw [hd]
  exact ⟨fun h ↦ (hReach i).mp (lt_of_le_of_ne (hPos i) (Ne.symm h)),
    fun h ↦ ((hReach i).mpr h).ne'⟩

/-- If the predecessor classes of the output-rank measure are unique, then the
capped LR face dimension is the number of its extremal supports. -/
theorem finrank_cappedBoundaryDirections_eq_card_outputRankExtremalSupports_of_uniquePredecessorClasses
    {lam mu nu : YoungDiagram} (hOne : coefficient lam mu nu = 1)
    (hUnique : (outputRankLatticeMeasure hOne).HasUniquePredecessorClasses) :
    Module.finrank ℝ (cappedBoundaryDirectionSubmodule lam mu nu) =
      Fintype.card (outputRankLatticeMeasure hOne).ExtremalSupportIndex :=
  finrank_cappedBoundaryDirections_eq_card_outputRankExtremalSupports_of_rootRealization hOne
    ((outputRankLatticeMeasure hOne).rootDescendantsRealizable_of_uniquePredecessorClasses
      (outputRankLatticeMeasure_has_missing_halfEdge hOne) hUnique)

end QtSelection.LR.Hive.Measure
