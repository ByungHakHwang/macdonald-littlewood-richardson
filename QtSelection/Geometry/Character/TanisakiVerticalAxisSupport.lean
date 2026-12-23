import QtSelection.Geometry.Character.TanisakiAxisTorusSupport
import QtSelection.Geometry.Character.TanisakiAxisTransposeAction

/-!
# Schur support of the actual vertical-zero quotient

Transposition exchanges the two torus weights and transports the
horizontal-zero trace bound of the transposed diagram to the
conjugate-partition bound for the vertical-zero quotient.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas QtSelection.Macdonald Column YoungDiagram

variable (μ : YoungDiagram)

/-- The weighted Frobenius coordinates of the vertical-zero quotient. -/
def monomialFiberVerticalZeroWeightedFrobeniusCoordinates (a b : QTFieldˣ) :
    μ.card.Partition → QTField :=
  monomialFiberHorizontalZeroWeightedFrobeniusCoordinates μ.transpose b a ∘
    (partitionDegreeCongr (card_transpose μ)).symm

theorem monomialFiberVerticalZeroWeightedFrobeniusCoordinates_partition (hPos : 0 < μ.card)
    (a b : QTFieldˣ) (σ : Equiv.Perm (OrderedLabel.{0} μ.card)) :
    monomialFiberVerticalZeroWeightedFrobeniusCoordinates μ a b
        (monomialLabelPartitionEquiv QTField μ σ.partition) =
      (partitionZ σ.partition : QTField)⁻¹ *
        LinearMap.trace QTField (monomialFiberVerticalZero QTField μ)
          ((monomialFiberVerticalZeroScale QTField μ a b).toLinearMap *
            (monomialFiberVerticalZeroRelabel QTField μ σ).toLinearMap) := by
  let e := diagramTransposeLabelEquiv QTField μ
  let τ := e.symm.permCongr σ
  have hPosT : 0 < μ.transpose.card := by rwa [card_transpose]
  have hparts : τ.partition.parts = σ.partition.parts := partition_parts_permCongr e.symm σ
  have hp : partitionDegreeCongr (card_transpose μ)
      (monomialLabelPartitionEquiv QTField μ.transpose τ.partition) =
        monomialLabelPartitionEquiv QTField μ σ.partition := by
    apply Nat.Partition.ext
    simpa only [partitionDegreeCongr_parts, monomialLabelPartitionEquiv] using hparts
  have hZ : partitionZ τ.partition = partitionZ σ.partition := by
    unfold partitionZ
    rw [hparts]
  unfold monomialFiberVerticalZeroWeightedFrobeniusCoordinates
  rw [Function.comp_apply, ← hp, Equiv.symm_apply_apply,
    monomialFiberHorizontalZeroWeightedFrobeniusCoordinates_partition μ.transpose hPosT,
    hZ, trace_monomialFiberVerticalZeroScale_mul_relabel_eq_transpose]

private theorem transport_powerSumVectorExpansion_support {n m N : ℕ} (e : n = m)
    (h : m ≤ N) (p : n.Partition) (f : n.Partition → QTField)
    (hf : powerSumVectorExpansion N f ∈ upperSchurSpan (e.le.trans h) p) :
    powerSumVectorExpansion N (f ∘ (partitionDegreeCongr e).symm) ∈
      upperSchurSpan h (partitionDegreeCongr e p) := by
  subst m
  exact hf

/-- The actual vertical-zero weighted trace has Schur support above the
conjugate of the original diagram's partition. -/
theorem monomialFiberVerticalZeroWeightedFrobenius_mem_upperSchurSpan {N : ℕ}
    (hN : μ.card ≤ N) (hPos : 0 < μ.card)
    (hRel : TanisakiRelationsHold QTField μ.transpose) (a b : QTFieldˣ) :
    powerSumVectorExpansion N (monomialFiberVerticalZeroWeightedFrobeniusCoordinates μ a b) ∈
      upperSchurSpan hN (μ.toPartition rfl).conjugate := by
  have hPosT : 0 < μ.transpose.card := by rwa [card_transpose]
  have h := monomialFiberHorizontalZeroWeightedFrobenius_mem_upperSchurSpan μ.transpose
    ((card_transpose μ).le.trans hN) hPosT hRel b a
  have h' := transport_powerSumVectorExpansion_support (card_transpose μ) hN _ _ h
  have hp : partitionDegreeCongr (card_transpose μ) (μ.transpose.toPartition rfl) =
      (μ.toPartition rfl).conjugate := by
    apply Nat.Partition.ext
    rw [partitionDegreeCongr_parts, Nat.Partition.conjugate_parts, ofPartition_toPartition,
      YoungDiagram.toPartition_parts]
  rw [hp] at h'
  exact h'

end QtSelection.Geometry.Character
