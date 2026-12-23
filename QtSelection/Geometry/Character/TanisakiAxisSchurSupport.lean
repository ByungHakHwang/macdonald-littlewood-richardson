import QtSelection.Geometry.Character.TanisakiAxisRepresentation
import QtSelection.Geometry.Character.SchurVirtualCharacter

/-!
# Hereditary Schur support for the horizontal-zero fibre

The complete character of the Tanisaki representation bounds the support
of every vertical degree of the actual horizontal-zero quotient.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas QtSelection.Macdonald MvPolynomial YoungDiagram Column
open PartitionDivision.Macdonald
open scoped TauCeti.DominanceOrder

private abbrev axisLabels (μ : YoungDiagram) := OrderedLabel.{0} μ.card

variable (μ : YoungDiagram)

local notation "Labels" => axisLabels μ

private theorem axisLabelCard : Fintype.card Labels = μ.card := by simp [axisLabels]

private def axisShape : (Fintype.card Labels).Partition :=
  μ.toPartition (axisLabelCard μ).symm

private theorem hallFrobeniusVector_tanisaki_eq_complete {N : ℕ}
    (h : Fintype.card Labels ≤ N) :
    hallFrobeniusVector QTField Labels h (tanisakiQuotientFDRep QTField μ).ρ =
      hallCompleteVector QTField Labels h (axisShape μ) := by
  apply hallClassFunction_injective
  rw [hallClassFunction_hallFrobeniusVector]
  funext σ
  rw [hallClassFunction_hallCompleteVector_apply]
  change LinearMap.trace QTField (tanisakiQuotient QTField μ)
      (tanisakiQuotientRelabel QTField μ σ).toLinearMap =
    (psumPart (Fin N) QTField σ.partition).coeff (TauCeti.partWeight (Fin N) (axisShape μ))
  let z : Fin N → QTField := fun i ↦ (i.val : QTField)
  have hz : Function.Injective z := fun i j hij ↦ Fin.ext (Nat.cast_injective hij)
  have hh : μ.colLen 0 ≤ N := by
    rw [axisLabelCard] at h
    apply le_trans _ h
    rw [YoungDiagram.colLen_eq_card, YoungDiagram.card, YoungDiagram.col]
    exact Finset.card_filter_le _ _
  rw [trace_tanisakiQuotientRelabel_eq_orbit QTField μ z hh hz σ,
    trace_tanisakiOrbitFunctionsRelabel_eq_coeff_psumPart μ σ QTField σ.partition rfl]
  have hwt : tanisakiOrbitRowExponent μ N =
      partitionVectorFinsupp (partitionIndex N (axisShape μ)) := by
    ext i
    simp only [tanisakiOrbitRowExponent, Finsupp.coe_equivFunOnFinite_symm,
      partitionVectorFinsupp_apply, partitionIndex, partitionVectorOfDiagram_apply,
      axisShape, ofPartition_toPartition]
  have hf : (psumPart (Fin N) QTField σ.partition).IsSymmetric :=
    (TauCeti.mem_symmetricHomogeneousSubmodule.mp (powerSumVector (K := QTField) N σ.partition).property).1
  rw [hwt, ← coeff_partWeight_fin hf]

private theorem hallCompleteVector_mem_schurSpan {N : ℕ}
    (h : Fintype.card Labels ≤ N) :
    hallCompleteVector QTField Labels h (axisShape μ) ∈
      Submodule.span QTField ((hallSchurBasis QTField Labels h) '' Set.Ici (axisShape μ)) := by
  rw [hallCompleteVector_eq_sum_kostka]
  apply Submodule.sum_mem
  intro p _
  by_cases hp : TauCeti.kostkaNumber p (axisShape μ) = 0
  · simp [hp]
  · exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨p, TauCeti.dominates_of_kostkaNumber_ne_zero hp, hallSchurBasis_apply _ _ _ _⟩)

private theorem transport_hallFrobeniusVector_schurSpan {α : Type} [Fintype α] [DecidableEq α]
    {n N : ℕ} (e : Fintype.card α = n) (hN : n ≤ N)
    (p : (Fintype.card α).Partition) {W : Type} [AddCommGroup W] [Module QTField W]
    (ρ : Representation QTField (Equiv.Perm α) W)
    (hs : hallFrobeniusVector QTField α (e.le.trans hN) ρ ∈
      Submodule.span QTField ((hallSchurBasis QTField α (e.le.trans hN)) '' Set.Ici p)) :
    powerSumVectorExpansion N
      (fun q : n.Partition ↦ frobeniusCoefficients (partitionTrace ρ) ((partitionDegreeCongr e).symm q)) ∈
        upperSchurSpan hN (partitionDegreeCongr e p) := by
  subst n
  change powerSumVectorExpansion N (frobeniusCoefficients (partitionTrace ρ)) ∈ upperSchurSpan hN p
  change _ ∈ upperSchurSpan hN p at hs
  rw [hallFrobeniusVector, Module.Basis.equivFun_symm_apply] at hs
  simpa only [Jack.parameterFreePowerBasis_apply, powerSumVectorExpansion] using hs

/-- Frobenius coordinates of the pure vertical degree piece of the
horizontal-zero fibre, indexed by the diagram's cardinality. -/
def monomialFiberHorizontalZeroFrobeniusCoordinates (d : ℕ) : μ.card.Partition → QTField :=
  fun p ↦ frobeniusCoefficients (partitionTrace (monomialFiberHorizontalZeroPieceRepresentation QTField μ d))
    ((partitionDegreeCongr (axisLabelCard μ)).symm p)

/-- If the geometric Tanisaki relations hold, the Schur support bound
holds on every pure vertical degree of the actual horizontal-zero fibre. -/
theorem monomialFiberHorizontalZeroFrobenius_mem_upperSchurSpan {N : ℕ} (hN : μ.card ≤ N)
    (hPos : 0 < μ.card) (hRel : TanisakiRelationsHold QTField μ) (d : ℕ) :
    powerSumVectorExpansion N (monomialFiberHorizontalZeroFrobeniusCoordinates μ d) ∈
      upperSchurSpan hN (μ.toPartition rfl) := by
  let iso := axisLabelCard μ
  let h := iso.le.trans hN
  have hSource : hallFrobeniusVector QTField Labels h (tanisakiQuotientFDRep QTField μ).ρ ∈
      Submodule.span QTField ((hallSchurBasis QTField Labels h) '' Set.Ici (axisShape μ)) := by
    rw [hallFrobeniusVector_tanisaki_eq_complete μ h]
    exact hallCompleteVector_mem_schurSpan μ h
  have hTarget := hallFrobeniusVector_mem_schurSpan_of_mono_epi QTField Labels h
    (horizontalZeroPieceToFDRep QTField μ hPos d) (tanisakiToHorizontalZeroFDRep QTField μ hPos hRel)
    (Set.Ici (axisShape μ)) hSource
  have hp : partitionDegreeCongr iso (axisShape μ) = μ.toPartition rfl := by
    apply Nat.Partition.ext
    rw [partitionDegreeCongr_parts]
    rfl
  have ht := transport_hallFrobeniusVector_schurSpan iso hN (axisShape μ)
    (monomialFiberHorizontalZeroPieceRepresentation QTField μ d) hTarget
  rw [hp] at ht
  exact ht

end QtSelection.Geometry.Character
