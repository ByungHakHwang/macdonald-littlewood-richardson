import QtSelection.Jack.MacdonaldBasis
import QtSelection.Jack.HookLimit
import QtSelection.Hook.Assignment
import QtSelection.Macdonald.Norm.OmegaEvaluation

/-!
# Stable Jack hook norms

The stable Macdonald norm specializes through the same local deformation as
its monic vector. Canceling the common deformation parameter in every hook
ratio gives the upper-to-lower Jack norm.
-/

noncomputable section

namespace QtSelection.Jack

open MvPolynomial YoungDiagram _root_.QtSelection.Macdonald

variable {N d : ℕ}

/-- The product of the lower Jack hook lengths of a diagram. -/
def jackDiagramLowerProduct (D : YoungDiagram) : JackField :=
  ∏ s ∈ D.cells, jackLowerFactor (hook D s)

/-- The product of the upper Jack hook lengths of a diagram. -/
def jackDiagramUpperProduct (D : YoungDiagram) : JackField :=
  ∏ s ∈ D.cells, jackUpperFactor (hook D s)

theorem jackDiagramLowerProduct_ne_zero (D : YoungDiagram) : jackDiagramLowerProduct D ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun s _ ↦ jackLowerFactor_ne_zero (hook D s)

private theorem realizePower_injective {K : Type*} [Field K] [CharZero K] (h : d ≤ N) :
    Function.Injective (realizePower N (d := d) (R := K)) := by
  let e := (parameterFreePowerBasis N d h K).equivFun
  intro x y hxy
  apply e.symm.injective
  apply Subtype.ext
  have hx := realizePower_equivFun h (e.symm x)
  have hy := realizePower_equivFun h (e.symm y)
  change realizePower N (e (e.symm x)) = _ at hx
  change realizePower N (e (e.symm y)) = _ at hy
  rw [LinearEquiv.apply_symm_apply] at hx hy
  exact hx.symm.trans (hxy.trans hy)

private theorem map_deformedStableCoordinates (h : d ≤ N) (p : d.Partition) :
    toRatFunc ∘ deformedCoordinates h ⟨partitionIndex N p, degree_partitionIndex h p⟩ =
      jackFieldMap ∘ (parameterFreePowerBasis N d h QTField).equivFun (stableMacdonaldPBasis h p) := by
  apply realizePower_injective h
  rw [← map_realizePower, ← deformedP, map_deformedP_toRatFunc, ← map_realizePower,
    realizePower_equivFun, coe_stableMacdonaldPBasis]

private theorem macdonaldNorm_eq_signedHookProduct (D : YoungDiagram) :
    diagramUpperProduct D / diagramLowerProduct D = hookProduct (0 - cellHookTable D.cells (hook D)) := by
  rw [hookProduct_sub, hookProduct_zero, hookProduct_cellHookTable, diagramUpperProduct,
    diagramLowerProduct]
  simp only [hookRatio, Finset.prod_div_distrib, one_div, inv_div]

private theorem jackNorm_eq_signedHookProduct (D : YoungDiagram) :
    jackDiagramUpperProduct D / jackDiagramLowerProduct D =
      jackHookProduct (0 - cellHookTable D.cells (hook D)) := by
  rw [jackHookProduct_sub, jackHookProduct_zero, jackDiagramUpperProduct, jackDiagramLowerProduct]
  simp only [cellHookTable, jackHookProduct_finset_sum, jackHookProduct_single, zpow_one,
    jackHookRatio, Finset.prod_div_distrib, one_div, inv_div]

/-- The squared Jack norm of a monic Jack polynomial is the product of its
upper hooks divided by the product of its lower hooks. -/
theorem jackCoordinates_pairing_self_eq_hookNorm (h : d ≤ N) (p : d.Partition) :
    let i : MonomialIndex N d := ⟨partitionIndex N p, degree_partitionIndex h p⟩
    jackPairing alpha d (jackCoordinates h i) (jackCoordinates h i) =
      jackDiagramUpperProduct (ofPartition p) / jackDiagramLowerProduct (ofPartition p) := by
  intro i
  rw [← residue_deformedCoordinates h i, ← residue_deformedPairing, jackNorm_eq_signedHookProduct]
  apply residue_eq_jackHookProduct
  change toRatFunc (deformedPairing (RatFunc.X : JackField) d _ _) = _
  rw [toRatFunc_deformedPairing_eq_jackFieldMap_genericPairing N d h
      (stableMacdonaldPBasis h p) (stableMacdonaldPBasis h p) _ _
      (map_deformedStableCoordinates h p) (map_deformedStableCoordinates h p),
    stableMacdonaldPBasis_pairing_self_eq_hookNorm, macdonaldNorm_eq_signedHookProduct]

end QtSelection.Jack
