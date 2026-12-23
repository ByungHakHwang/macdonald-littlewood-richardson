import QtSelection.Geometry.Character.HaimanAxisSchurHomCriterion

/-!
# The ordinary Schur Hom tests on zero-th axis homology
-/

noncomputable section

open CategoryTheory

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable Column QtSelection.Jack
open scoped TauCeti.DominanceOrder

private theorem finrank_schurHom_eq_zero_of_powerSumTrace_mem_upperSchurSpan
    {α : Type} [Fintype α] [DecidableEq α] {n N : ℕ}
    (e : Fintype.card α = n) (hN : n ≤ N) (p q : n.Partition) (hq : ¬p ≤ q)
    (V : FDRep QTField (Equiv.Perm α))
    (h : powerSumVectorExpansion N (fun r : n.Partition ↦
      (partitionZ r : QTField)⁻¹ * LinearMap.trace QTField V
        (V.ρ (Classical.choose (partition_surjective (α := α) ((partitionDegreeCongr e).symm r))))) ∈
      upperSchurSpan hN p) :
    Module.finrank QTField
      (hallSchurCharacterRepresentation QTField α (e.le.trans hN) ((partitionDegreeCongr e).symm q) ⟶ V) = 0 := by
  subst n
  let B := hallSchurBasis QTField α hN
  let v := hallFrobeniusVector QTField α hN V.ρ
  have hv : v ∈ Submodule.span QTField (B '' Set.Ici p) := by
    change hallFrobeniusVector QTField α hN V.ρ ∈ upperSchurSpan hN p
    rw [hallFrobeniusVector, Module.Basis.equivFun_symm_apply]
    have hchar (r : (Fintype.card α).Partition) : partitionTrace V.ρ r =
        LinearMap.trace QTField V (V.ρ (Classical.choose
          (partition_surjective (α := α) ((partitionDegreeCongr rfl).symm r)))) := by
      let σ := Classical.choose (partition_surjective (α := α) ((partitionDegreeCongr rfl).symm r))
      have hσ : σ.partition = r := Classical.choose_spec
        (partition_surjective (α := α) ((partitionDegreeCongr rfl).symm r))
      change partitionTrace V.ρ r = V.character σ
      rw [← hσ, partitionTrace_partition]
      rfl
    simpa only [powerSumVectorExpansion, parameterFreePowerBasis_apply, frobeniusCoefficients, hchar] using h
  have hcoeff : B.repr v q = 0 := by
    by_contra hnonzero
    exact hq ((B.mem_span_image.mp hv) (Finsupp.mem_support_iff.mpr hnonzero))
  change (hallSchurBasis QTField α hN).repr (hallFrobeniusVector QTField α hN V.ρ) q = 0 at hcoeff
  rw [hallFrobeniusVector_schurCoordinate_eq_finrank] at hcoeff
  exact Nat.cast_eq_zero.mp hcoeff

private abbrev axisLabels (μ : YoungDiagram) := OrderedLabel.{0} μ.card

variable (μ : YoungDiagram)
local notation "L" => axisLabels μ

private theorem ordinary_axis_zero_trace_eq_weighted (hμ : 0 < μ.card) (axis : Bool) (q : μ.card.Partition) :
    monomialAxisKoszulHomologyCoordinates QTField μ (monomialAxisKoszulComplex QTField μ axis)
        (monomialAxisKoszulAction QTField μ hμ 1 1 axis) 0 q =
      if axis then monomialFiberVerticalZeroWeightedFrobeniusCoordinates μ 1 1 q
      else monomialFiberHorizontalZeroWeightedFrobeniusCoordinates μ 1 1 q := by
  let σ : Equiv.Perm L := Classical.choose
    (partition_surjective (α := L) ((monomialLabelPartitionEquiv QTField μ).symm q))
  have hp : monomialLabelPartitionEquiv QTField μ σ.partition = q :=
    (monomialLabelPartitionEquiv QTField μ).eq_symm_apply.mp
      (Classical.choose_spec (partition_surjective (α := L) ((monomialLabelPartitionEquiv QTField μ).symm q)))
  have hZ : partitionZ σ.partition = partitionZ q := by
    rw [← hp, monomialLabelPartitionEquiv, partitionDegreeCongr_partitionZ]
  cases axis
  · change (partitionZ q : QTField)⁻¹ * LinearMap.trace QTField _
      ((monomialAxisKoszulAction QTField μ hμ 1 1 false σ).onHomology 0) =
        monomialFiberHorizontalZeroWeightedFrobeniusCoordinates μ 1 1 q
    have h := monomialFiberHorizontalZeroWeightedFrobeniusCoordinates_partition μ hμ 1 1 σ
    rw [hp, hZ] at h
    rw [trace_monomialHorizontalKoszulAction_homologyZero, h]
  · change (partitionZ q : QTField)⁻¹ * LinearMap.trace QTField _
      ((monomialAxisKoszulAction QTField μ hμ 1 1 true σ).onHomology 0) =
        monomialFiberVerticalZeroWeightedFrobeniusCoordinates μ 1 1 q
    have h := monomialFiberVerticalZeroWeightedFrobeniusCoordinates_partition μ hμ 1 1 σ
    rw [hp, hZ] at h
    rw [trace_monomialVerticalKoszulAction_homologyZero, h]

/-- The whole zero-th ordered-axis Koszul homology passes the ordinary Schur Hom test. -/
theorem monomialAxisKoszulZeroSchurHom_eq_zero
    [Module.Flat (CoordinateRing QTField (ferrersWords (diagramFerrersIndex μ)))
      (reducedOrderedChartRing QTField (diagramFerrersIndex μ))]
    [Module.Flat (CoordinateRing QTField (ferrersWords (diagramFerrersIndex μ.transpose)))
      (reducedOrderedChartRing QTField (diagramFerrersIndex μ.transpose))]
    (hμ : 0 < μ.card) {N : ℕ} (hN : μ.card ≤ N)
    (axis : Bool) (q : μ.card.Partition)
    (hq : ¬(if axis then (μ.toPartition rfl).conjugate else μ.toPartition rfl) ≤ q) :
    Module.finrank QTField (monomialAxisKoszulSchurTestRepresentation μ hN q ⟶
      monomialAxisKoszulHomologyFDRep QTField μ hμ axis 0) = 0 := by
  apply finrank_schurHom_eq_zero_of_powerSumTrace_mem_upperSchurSpan (monomialAxisLabelCard μ) hN _ q hq
  change powerSumVectorExpansion N (monomialAxisKoszulHomologyCoordinates QTField μ
    (monomialAxisKoszulComplex QTField μ axis) (monomialAxisKoszulAction QTField μ hμ 1 1 axis) 0) ∈ _
  rw [show monomialAxisKoszulHomologyCoordinates QTField μ (monomialAxisKoszulComplex QTField μ axis)
      (monomialAxisKoszulAction QTField μ hμ 1 1 axis) 0 = _ from
    funext (ordinary_axis_zero_trace_eq_weighted μ hμ axis)]
  cases axis
  · exact monomialFiberHorizontalZeroWeightedFrobenius_mem_upperSchurSpan μ hN hμ
      (RowPolynomials.tanisakiRelationsHold_of_chartFlat μ QTField hμ) 1 1
  · have hμT : 0 < μ.transpose.card := by rwa [YoungDiagram.card_transpose]
    let _ : Module.Flat (CoordinateRing QTField (ferrersWords (diagramFerrersIndex μ.transpose.transpose)))
        (reducedOrderedChartRing QTField (diagramFerrersIndex μ.transpose.transpose)) := by
      rw [YoungDiagram.transpose_transpose]
      infer_instance
    exact monomialFiberVerticalZeroWeightedFrobenius_mem_upperSchurSpan μ hN hμ
      (RowPolynomials.tanisakiRelationsHold_of_chartFlat μ.transpose QTField hμT) 1 1

end QtSelection.Geometry.Character
