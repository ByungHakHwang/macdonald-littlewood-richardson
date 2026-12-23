import QtSelection.Geometry.Character.HaimanAxisKoszulZeroEquivariance
import QtSelection.Geometry.Character.HaimanAxisKoszulCriterion
import QtSelection.Geometry.Character.TanisakiAxisTorusSupport
import QtSelection.Geometry.RowPolynomial.TanisakiFiber

/-!
# Schur support in degree zero of the actual horizontal Koszul complex
-/

noncomputable section

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable Column

variable (K : Type) [Field K] (μ : YoungDiagram)

private abbrev orderedLabels (n : ℕ) : Type := OrderedLabel.{0} n

local notation "L" => orderedLabels μ.card
local notation "C₀" => monomialAxisKoszulComplex K μ false
local notation "Q" => monomialFiberHorizontalZero K μ

local instance : AddCommGroup ((C₀).cycles 0) :=
  Submodule.addCommGroup (R := K) (M := monomialAxisKoszulTerm K μ 0) ((C₀).cycles 0)

local instance : Module K ((C₀).cycles 0) :=
  Submodule.module (R := K) (M := monomialAxisKoszulTerm K μ 0) ((C₀).cycles 0)

/-- The torus and label trace on degree-zero horizontal Koszul homology
is the trace of the actual horizontal-zero fibre quotient. -/
theorem trace_monomialHorizontalKoszulAction_homologyZero (hμ : 0 < μ.card)
    (a b : Kˣ) (σ : Equiv.Perm L) :
    LinearMap.trace K ((C₀).homology 0) ((monomialAxisKoszulAction K μ hμ a b false σ).onHomology 0) =
      LinearMap.trace K Q ((monomialFiberHorizontalZeroScale K μ a b).toLinearMap *
        monomialFiberHorizontalZeroLabelRepresentation K μ σ) := by
  let e := monomialHorizontalKoszulHomologyZeroEquiv K μ
  let A := monomialAxisKoszulAction K μ hμ a b false σ
  let f : Q →ₗ[K] Q := (monomialFiberHorizontalZeroScale K μ a b).toLinearMap *
        monomialFiberHorizontalZeroLabelRepresentation K μ σ
  have hComm : e.toLinearMap.comp (A.onHomology 0) = f.comp e.toLinearMap := by
    apply LinearMap.ext
    intro t
    refine Submodule.Quotient.induction_on _ t fun z ↦ ?_
    change e (A.onHomology 0 (Submodule.Quotient.mk z)) =
      monomialFiberHorizontalZeroScale K μ a b (monomialFiberHorizontalZeroRelabel K μ σ
        (e (Submodule.Quotient.mk z)))
    unfold e A
    rw [monomialHorizontalKoszulHomologyZeroEquiv_onHomology_mk, monomialHorizontalKoszulHomologyZeroEquiv_mk,
      monomialFiberHorizontalZeroRelabel_mk_of_pos K μ hμ, monomialFiberHorizontalZeroScale_mk]
    rfl
  have he : e.conj (A.onHomology 0) = f := by
    apply LinearMap.ext
    intro t
    have ht := DFunLike.congr_fun hComm (e.symm t)
    change e (A.onHomology 0 (e.symm t)) = f t
    exact ht.trans (congrArg f (e.apply_symm_apply t))
  rw [← LinearMap.trace_conj' (A.onHomology 0) e, he]

private abbrev parameterQ : QTFieldˣ := Units.mk0 qParameter qParameter_ne_zero
private abbrev parameterT : QTFieldˣ := Units.mk0 tParameter⁻¹ (inv_ne_zero tParameter_ne_zero)

theorem monomialAxisKoszulHorizontalZeroFrobeniusCoordinates_eq (hμ : 0 < μ.card) :
    monomialAxisKoszulFrobeniusCoordinates μ hμ false 0 =
      monomialFiberHorizontalZeroWeightedFrobeniusCoordinates μ parameterQ parameterT := by
  funext p
  let σ : Equiv.Perm L := Classical.choose
    (partition_surjective (α := L) ((monomialLabelPartitionEquiv QTField μ).symm p))
  change (partitionZ p : QTField)⁻¹ *
      LinearMap.trace QTField ((monomialAxisKoszulComplex QTField μ false).homology 0)
        ((monomialAxisKoszulAction QTField μ hμ parameterQ parameterT false σ).onHomology 0) =
    (partitionZ p : QTField)⁻¹ * LinearMap.trace QTField (monomialFiberHorizontalZero QTField μ)
      ((monomialFiberHorizontalZeroScale QTField μ parameterQ parameterT).toLinearMap *
        monomialFiberHorizontalZeroLabelRepresentation QTField μ σ)
  rw [trace_monomialHorizontalKoszulAction_homologyZero]

/-- If the transposed ordered chart is flat, then the Frobenius expansion in degree zero of the
actual horizontal Koszul complex lies in the upper Schur span of `μ`. -/
theorem monomialAxisKoszulHorizontalZeroFrobenius_mem_upperSchurSpan {N : ℕ}
    [Module.Flat (CoordinateRing QTField (ferrersWords (diagramFerrersIndex μ.transpose)))
      (reducedOrderedChartRing QTField (diagramFerrersIndex μ.transpose))]
    (hμ : 0 < μ.card) (hN : μ.card ≤ N) :
    powerSumVectorExpansion N (monomialAxisKoszulFrobeniusCoordinates μ hμ false 0) ∈
      upperSchurSpan hN (μ.toPartition rfl) := by
  rw [monomialAxisKoszulHorizontalZeroFrobeniusCoordinates_eq]
  exact monomialFiberHorizontalZeroWeightedFrobenius_mem_upperSchurSpan μ hN hμ
    (RowPolynomials.tanisakiRelationsHold_of_chartFlat μ QTField hμ) parameterQ parameterT

end QtSelection.Geometry.Character
