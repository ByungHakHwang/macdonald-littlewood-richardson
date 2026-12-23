import QtSelection.Factorization.SelectedHooks
import QtSelection.Jack.HookLimit
import QtSelection.Jack.StableStructureCoefficients

/-!
# Jack specialization of a selected Macdonald hook product

The same tagged cells give the Jack hook ratio product after specialization.
This implication applies independently of how the original cells are assigned.
-/

noncomputable section

namespace QtSelection.Jack

open _root_.QtSelection.Macdonald (stableStructureCoeff)

/-- The Jack ratio product of the selected cells, with inputs in the denominator. -/
def selectedJackCellProduct (T : DiagramTriple) (S : Finset (Role × (ℕ × ℕ))) : JackField :=
  (∏ p ∈ S.filter (fun p ↦ p.1 = .output), jackHookRatio (hook (T.diagram p.1) p.2)) /
    ((∏ p ∈ S.filter (fun p ↦ p.1 = .left), jackHookRatio (hook (T.diagram p.1) p.2)) *
     (∏ p ∈ S.filter (fun p ↦ p.1 = .right), jackHookRatio (hook (T.diagram p.1) p.2)))

private theorem jackHookProduct_cellHookTable {ι : Type*} (s : Finset ι) (hooks : ι → Hook) :
    jackHookProduct (cellHookTable s hooks) = ∏ i ∈ s, jackHookRatio (hooks i) := by
  simp [cellHookTable, jackHookProduct_finset_sum]

private theorem selectedJackCellProduct_eq_jackHookProduct (T : DiagramTriple)
    (S : Finset (Role × (ℕ × ℕ))) :
    selectedJackCellProduct T S = jackHookProduct (T.selectedCellHookTable S) := by
  simp only [selectedJackCellProduct, DiagramTriple.selectedCellHookTable, jackHookProduct_sub,
    jackHookProduct_cellHookTable, div_div]

/-- Every signed Macdonald hook factorization specializes to a Jack hook factorization. -/
theorem stableJackStructureCoeff_eq_jackHookProduct (lam mu nu : YoungDiagram)
    (β : Hook →₀ ℤ) (h : stableStructureCoeff lam mu nu = hookProduct β) :
    stableJackStructureCoeff lam mu nu = jackHookProduct β := by
  unfold stableJackStructureCoeff
  apply residue_eq_jackHookProduct
  rw [toRatFunc_stableLocalStructureCoeff, h]

/-- If the hook product of the selected cells is the stable Macdonald structure coefficient,
then the Jack hook product of the same cells is the stable monic Jack structure coefficient. -/
theorem stableJackStructureCoeff_eq_selectedJackCellProduct (T : DiagramTriple)
    (S : Finset (Role × (ℕ × ℕ)))
    (h : stableStructureCoeff T.left T.right T.output = T.selectedCellProduct S) :
    stableJackStructureCoeff T.left T.right T.output = selectedJackCellProduct T S := by
  rw [T.selectedCellProduct_eq_hookProduct] at h
  rw [selectedJackCellProduct_eq_jackHookProduct]
  exact stableJackStructureCoeff_eq_jackHookProduct T.left T.right T.output _ h

end QtSelection.Jack
