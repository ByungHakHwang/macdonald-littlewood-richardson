import QtSelection.Geometry.Character.TanisakiAxisSchurSupport
import QtSelection.Geometry.Character.MonomialFrobenius

/-!
# Weighted Schur support on the horizontal-zero fibre

The support bound on each vertical piece is preserved by a finite weighted
sum, with the degree coordinates evaluated at the specified cycle type.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas QtSelection.Macdonald Column

variable (μ : YoungDiagram)

theorem monomialFiberHorizontalZeroFrobeniusCoordinates_partition (d : ℕ)
    (σ : Equiv.Perm (OrderedLabel.{0} μ.card)) :
    monomialFiberHorizontalZeroFrobeniusCoordinates μ d
        (monomialLabelPartitionEquiv QTField μ σ.partition) =
      (partitionZ σ.partition : QTField)⁻¹ *
        LinearMap.trace QTField _ (monomialFiberHorizontalZeroPieceRelabel QTField μ σ d) := by
  unfold monomialFiberHorizontalZeroFrobeniusCoordinates
  change frobeniusCoefficients (partitionTrace (monomialFiberHorizontalZeroPieceRepresentation QTField μ d))
    ((monomialLabelPartitionEquiv QTField μ).symm (monomialLabelPartitionEquiv QTField μ σ.partition)) = _
  rw [Equiv.symm_apply_apply, frobeniusCoefficients, partitionTrace_partition]
  rfl

/-- Finite weighted sums of the vertical degree characters have the same
Schur dominance bound. -/
theorem monomialFiberHorizontalZeroFrobenius_sum_mem_upperSchurSpan {N : ℕ} (hN : μ.card ≤ N)
    (hPos : 0 < μ.card) (hRel : TanisakiRelationsHold QTField μ) (degrees : Finset ℕ)
    (weight : ℕ → QTField) :
    powerSumVectorExpansion N (fun p ↦ ∑ d ∈ degrees,
      weight d * monomialFiberHorizontalZeroFrobeniusCoordinates μ d p) ∈
      upperSchurSpan hN (μ.toPartition rfl) := by
  have hsum : powerSumVectorExpansion N (fun p ↦ ∑ d ∈ degrees,
      weight d * monomialFiberHorizontalZeroFrobeniusCoordinates μ d p) =
        ∑ d ∈ degrees, weight d • powerSumVectorExpansion N
          (monomialFiberHorizontalZeroFrobeniusCoordinates μ d) := by
    unfold powerSumVectorExpansion
    simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  rw [hsum]
  exact Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _
    (monomialFiberHorizontalZeroFrobenius_mem_upperSchurSpan μ hN hPos hRel d)

end QtSelection.Geometry.Character
