import QtSelection.Hook.Balance
import QtSelection.Macdonald.Invariance
import QtSelection.Macdonald.Stability
import QtSelection.Diagram

/-!
# Balance for Macdonald structure coefficients

Simultaneous inversion fixes the Macdonald basis and its structure
coefficients. Consequently every cell ratio product that equals a
structure coefficient has balanced selected cell counts.
-/

namespace QtSelection.Macdonald

variable {N : ℕ}

@[simp] theorem invert_structureCoeff (lam mu nu : Nat.PartitionVector N) :
    invertQTParameters (structureCoeff lam mu nu) = structureCoeff lam mu nu :=
  map_structureCoeff_of_map_macdonaldP invertQTParameters.toRingHom
    (fun p ↦ map_macdonaldP_of_params_inv invertQTParameters.toRingHom
      invertQTParameters_q invertQTParameters_t p) lam mu nu

@[simp] theorem invert_stableStructureCoeff (lam mu nu : YoungDiagram) :
    invertQTParameters (stableStructureCoeff lam mu nu) = stableStructureCoeff lam mu nu := by
  unfold stableStructureCoeff
  dsimp only
  exact invert_structureCoeff _ _ _

/-- If the stable structure coefficient is the product of the hook ratios over `output`
divided by the products over `left` and `right`, then `output` has as many cells as
`left` and `right` together. -/
theorem card_balance_of_stableStructureCoeff_eq_cell_product
    (lam mu nu : YoungDiagram)
    (left : Finset {c : ℕ × ℕ // c ∈ lam})
    (right : Finset {c : ℕ × ℕ // c ∈ mu})
    (output : Finset {c : ℕ × ℕ // c ∈ nu}) :
    let product := (∏ cell ∈ output, hookRatio (hook nu cell)) /
      ((∏ cell ∈ left, hookRatio (hook lam cell)) *
        (∏ cell ∈ right, hookRatio (hook mu cell)))
    stableStructureCoeff lam mu nu = product → output.card = left.card + right.card := by
  intro product hproduct
  apply card_balance_of_invariant_cell_product left right output
    (fun cell ↦ hook lam cell) (fun cell ↦ hook mu cell) (fun cell ↦ hook nu cell)
  change invertQTParameters product = product
  rw [← hproduct, invert_stableStructureCoeff]

end QtSelection.Macdonald
