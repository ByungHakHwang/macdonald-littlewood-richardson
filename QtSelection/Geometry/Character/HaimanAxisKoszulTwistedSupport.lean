import QtSelection.Geometry.Character.HaimanAxisKoszulSupport
import QtSelection.Geometry.Character.HaimanAxisKoszulRepresentation
import QtSelection.Geometry.Character.SchurTwistedTraceSupport

/-!
# Schur tests for the actual one-axis Koszul homology

The actual combined action is the torus-weighted trace of the pure label
representation. Vanishing of its equivariant Hom spaces outside a
dominance bound implies the desired weighted support bound.
-/

noncomputable section

open CategoryTheory

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas QtSelection.Macdonald
open scoped TauCeti.DominanceOrder

private abbrev axisTwistedLabels (μ : YoungDiagram) := OrderedLabel.{0} μ.card

variable (μ : YoungDiagram)

local notation "Labels" => axisTwistedLabels μ
local notation "C" => monomialAxisKoszulComplex QTField μ

theorem monomialAxisLabelCard : Fintype.card Labels = μ.card := by simp [axisTwistedLabels]

/-- The Schur-character tester on the actual monomial label group. -/
def monomialAxisKoszulSchurTestRepresentation {N : ℕ} (hN : μ.card ≤ N) (p : μ.card.Partition) :
    FDRep QTField (Equiv.Perm Labels) :=
  hallSchurCharacterRepresentation QTField Labels ((monomialAxisLabelCard μ).le.trans hN)
    ((monomialLabelPartitionEquiv QTField μ).symm p)

/-- Vanishing of the ordinary Schur test spaces forces the weighted Schur bound
on an actual coordinate Koszul homology group. -/
theorem monomialAxisKoszulHomologyFrobenius_mem_upperSchurSpan_of_schurHom_eq_zero
    (hμ : 0 < μ.card) (a b : QTFieldˣ) (axis : Bool) (r : ℕ) {N : ℕ} (hN : μ.card ≤ N)
    (p : μ.card.Partition)
    (hHom : ∀ q : μ.card.Partition, ¬p ≤ q →
      Module.finrank QTField (monomialAxisKoszulSchurTestRepresentation μ hN q ⟶
        monomialAxisKoszulHomologyFDRep QTField μ hμ axis r) = 0) :
    powerSumVectorExpansion N (monomialAxisKoszulHomologyCoordinates QTField μ (C axis)
      (monomialAxisKoszulAction QTField μ hμ a b axis) r) ∈ upperSchurSpan hN p := by
  let V := monomialAxisKoszulHomologyFDRep QTField μ hμ axis r
  let T : Module.End QTField V := monomialAxisKoszulHomologyTorusMap QTField μ hμ axis r a b
  have hT (σ : Equiv.Perm Labels) : Commute T (V.ρ σ) :=
    monomialAxisKoszulHomologyTorusMap_commute_label QTField μ hμ axis r a b σ
  let c : μ.card.Partition → QTField := fun q ↦
    (partitionZ q : QTField)⁻¹ * LinearMap.trace QTField V
      (T * V.ρ (Classical.choose (partition_surjective (α := Labels)
        ((monomialLabelPartitionEquiv QTField μ).symm q))))
  have hc : powerSumVectorExpansion N c ∈ upperSchurSpan hN p :=
    powerSumVectorExpansion_weightedTrace_mem_upperSchurSpan (monomialAxisLabelCard μ)
      hN p V T hT hHom
  have hcoords : c = monomialAxisKoszulHomologyCoordinates QTField μ (C axis)
      (monomialAxisKoszulAction QTField μ hμ a b axis) r := by
    funext q
    let σ := Classical.choose (partition_surjective (α := Labels)
      ((monomialLabelPartitionEquiv QTField μ).symm q))
    exact congrArg (fun f : Module.End QTField ((C axis).homology r) ↦
      (partitionZ q : QTField)⁻¹ * LinearMap.trace QTField _ f)
      (monomialAxisKoszulAction_onHomology_eq_torus_mul_label QTField μ hμ axis r a b σ).symm
  rw [hcoords] at hc
  exact hc

end QtSelection.Geometry.Character
