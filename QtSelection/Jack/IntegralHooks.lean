import QtSelection.Jack.IntegralPairing
import QtSelection.Jack.AssignedHooks

/-!
# The selected-hook formula for integral Jack polynomials
-/

noncomputable section

namespace QtSelection.Jack

open YoungDiagram _root_.QtSelection.Macdonald

variable {N d e : ℕ}

/-- If the product of the selected cells is the stable Macdonald structure coefficient,
then the integral Jack pairing is the product of the Jack hook factors assigned to the cells.
There is one factor for each tagged cell and equally many factors of each kind. -/
theorem jackHomPairing_multiply_integralJackP_eq_assigned (h : d + e ≤ N)
    (p : d.Partition) (q : e.Partition) (r : (d + e).Partition) :
    let T : DiagramTriple := ⟨ofPartition p, ofPartition q, ofPartition r⟩
    ∀ {S : Finset (Role × (ℕ × ℕ))}, S ⊆ T.taggedCells →
      stableStructureCoeff T.left T.right T.output = T.selectedCellProduct S →
      jackHomPairing h (multiplyHomogeneous N d e (integralJackP (by omega) p)
        (integralJackP (by omega) q)) (integralJackP h r) =
        (∏ c ∈ T.taggedCells, assignedJackHook T S c) ∧
      (T.taggedCells.filter (usesUpperJackHook S)).card = T.output.card ∧
      (T.taggedCells.filter (fun c ↦ ¬ usesUpperJackHook S c)).card = T.output.card := by
  intro T S hS hProduct
  refine ⟨?_, assignedJackHook_card_eq_output_card T hS hProduct⟩
  rw [jackHomPairing_multiply_integralJackP h]
  exact stableJackStructureCoeff_mul_hook_products_eq_assigned T hS hProduct

end QtSelection.Jack
