import QtSelection.Geometry.Character.TanisakiAxisWeightedSupport
import QtSelection.Geometry.Character.TanisakiAxisTorusTrace

/-!
# The Schur bound for the actual horizontal-zero torus trace

The quotient trace under coordinate rescaling and relabelling is the sum
of its vertical degree traces, so it has the same Schur support bound.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas QtSelection.Macdonald Column

private instance : Infinite QTField :=
  Infinite.of_injective (algebraMap ℚ QTField) (algebraMap ℚ QTField).injective

private abbrev axisTorusLabels (μ : YoungDiagram) := OrderedLabel.{0} μ.card

variable (μ : YoungDiagram)

local notation "Labels" => axisTorusLabels μ

private def axisTorusCycleRepresentative (p : μ.card.Partition) : Equiv.Perm Labels :=
  Classical.choose (partition_surjective (α := Labels) ((monomialLabelPartitionEquiv QTField μ).symm p))

private theorem axisTorusCycleRepresentative_partition (p : μ.card.Partition) :
    monomialLabelPartitionEquiv QTField μ (axisTorusCycleRepresentative μ p).partition = p :=
  (monomialLabelPartitionEquiv QTField μ).eq_symm_apply.mp
    (Classical.choose_spec (partition_surjective (α := Labels)
      ((monomialLabelPartitionEquiv QTField μ).symm p)))

/-- The Frobenius power-sum coordinates of the weighted trace of the actual quotient. -/
def monomialFiberHorizontalZeroWeightedFrobeniusCoordinates (a b : QTFieldˣ) (p : μ.card.Partition) :
    QTField :=
  (partitionZ p : QTField)⁻¹ *
    LinearMap.trace QTField (monomialFiberHorizontalZero QTField μ)
      ((monomialFiberHorizontalZeroScale QTField μ a b).toLinearMap *
        monomialFiberHorizontalZeroLabelRepresentation QTField μ (axisTorusCycleRepresentative μ p))

theorem monomialFiberHorizontalZeroWeightedFrobeniusCoordinates_eq_sum (hPos : 0 < μ.card)
    (a b : QTFieldˣ) (p : μ.card.Partition) :
    monomialFiberHorizontalZeroWeightedFrobeniusCoordinates μ a b p =
      ∑ d ∈ monomialFiberHorizontalZeroVerticalSupport QTField μ hPos,
        (b : QTField) ^ d * monomialFiberHorizontalZeroFrobeniusCoordinates μ d p := by
  unfold monomialFiberHorizontalZeroWeightedFrobeniusCoordinates
  let σ := axisTorusCycleRepresentative μ p
  have hp : monomialLabelPartitionEquiv QTField μ σ.partition = p :=
    axisTorusCycleRepresentative_partition μ p
  have hZ : partitionZ σ.partition = partitionZ p := by
    rw [← hp, monomialLabelPartitionEquiv, partitionDegreeCongr_partitionZ]
  rw [trace_monomialFiberHorizontalZeroScale_mul_relabel QTField μ hPos, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hd := monomialFiberHorizontalZeroFrobeniusCoordinates_partition μ d σ
  rw [hp, hZ] at hd
  rw [hd]
  ring

theorem monomialFiberHorizontalZeroWeightedFrobeniusCoordinates_partition (hPos : 0 < μ.card)
    (a b : QTFieldˣ) (σ : Equiv.Perm Labels) :
    monomialFiberHorizontalZeroWeightedFrobeniusCoordinates μ a b
        (monomialLabelPartitionEquiv QTField μ σ.partition) =
      (partitionZ σ.partition : QTField)⁻¹ *
        LinearMap.trace QTField (monomialFiberHorizontalZero QTField μ)
          ((monomialFiberHorizontalZeroScale QTField μ a b).toLinearMap *
            monomialFiberHorizontalZeroLabelRepresentation QTField μ σ) := by
  rw [monomialFiberHorizontalZeroWeightedFrobeniusCoordinates_eq_sum μ hPos,
    trace_monomialFiberHorizontalZeroScale_mul_relabel QTField μ hPos, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [monomialFiberHorizontalZeroFrobeniusCoordinates_partition μ d σ]
  ring

/-- The full weighted torus trace on the horizontal-zero fibre obeys the
Schur bound for its Young diagram once the geometric Tanisaki relations hold. -/
theorem monomialFiberHorizontalZeroWeightedFrobenius_mem_upperSchurSpan {N : ℕ} (hN : μ.card ≤ N)
    (hPos : 0 < μ.card) (hRel : TanisakiRelationsHold QTField μ) (a b : QTFieldˣ) :
    powerSumVectorExpansion N (monomialFiberHorizontalZeroWeightedFrobeniusCoordinates μ a b) ∈
      upperSchurSpan hN (μ.toPartition rfl) := by
  have he : monomialFiberHorizontalZeroWeightedFrobeniusCoordinates μ a b =
      fun p ↦ ∑ d ∈ monomialFiberHorizontalZeroVerticalSupport QTField μ hPos,
        (b : QTField) ^ d * monomialFiberHorizontalZeroFrobeniusCoordinates μ d p := by
    funext p
    exact monomialFiberHorizontalZeroWeightedFrobeniusCoordinates_eq_sum μ hPos a b p
  rw [he]
  exact monomialFiberHorizontalZeroFrobenius_sum_mem_upperSchurSpan μ hN hPos hRel _ _

end QtSelection.Geometry.Character
