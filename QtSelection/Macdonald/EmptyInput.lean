import QtSelection.Diagram
import QtSelection.FirstOrder.HookLengths
import QtSelection.Macdonald.Stability
import QtSelection.Macdonald.StructureDerivative.Diagram
import PartitionDivision.Macdonald.PieriInduction

/-!
# An empty input in the stable structure coefficient
-/

namespace QtSelection

open PartitionDivision.Macdonald

theorem stretch_bot (n : ℕ) : stretch n (⊥ : YoungDiagram) = ⊥ := by
  apply YoungDiagram.rowLen_injective
  funext i
  rw [rowLen_stretch, YoungDiagram.rowLen_bot, Nat.mul_zero]

/-- A Littlewood–Richardson coefficient of one with empty left input
identifies the output with the right input. -/
theorem LR.output_eq_of_coefficient_bot_left_eq_one {D L : YoungDiagram}
    (hOne : LR.coefficient ⊥ D L = 1) : L = D := by
  by_contra hNe
  change Nat.card (TauCeti.LRTableau ⊥ L D) = 1 at hOne
  rw [TauCeti.natCard_lrTableau_bot_left, ite_eq_right hNe] at hOne
  exact Nat.zero_ne_one hOne

/-- A Littlewood–Richardson coefficient of one with empty right input
identifies the output with the left input. -/
theorem LR.output_eq_of_coefficient_bot_right_eq_one {D L : YoungDiagram}
    (hOne : LR.coefficient D ⊥ L = 1) : L = D := by
  by_contra hNe
  change Nat.card (TauCeti.LRTableau D L ⊥) = 1 at hOne
  rw [TauCeti.natCard_lrTableau_bot_right, ite_eq_right hNe] at hOne
  exact Nat.zero_ne_one hOne

namespace Macdonald

/-- The stable structure coefficient is symmetric in the two inputs. -/
theorem stableStructureCoeff_comm (lam mu nu : YoungDiagram) :
    stableStructureCoeff lam mu nu = stableStructureCoeff mu lam nu := by
  have hN : requiredVariables lam mu nu = requiredVariables mu lam nu := by
    exact max_left_comm _ _ _
  simp only [stableStructureCoeff, structureCoeff, productCoeff]
  rw [hN, mul_comm]

open Classical in
/-- Multiplication by the Macdonald basis element of the empty diagram has
the identity matrix in the stable basis. -/
theorem stableStructureCoeff_bot_left (mu nu : YoungDiagram) :
    stableStructureCoeff ⊥ mu nu = if mu = nu then 1 else 0 := by
  classical
  let N := requiredVariables ⊥ mu nu
  have hBot : partitionVectorOfDiagram N (⊥ : YoungDiagram) = 0 := by
    apply Nat.PartitionVector.ext
    intro i
    exact YoungDiagram.rowLen_bot i
  have hOne : basis N (0 : Nat.PartitionVector N) = 1 := by
    apply Subtype.ext
    rw [coe_basis]
    exact MvPolynomial.macdonaldP_zero
  have hMu : mu.colLen 0 ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hNu : nu.colLen 0 ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have hEq : partitionVectorOfDiagram N mu = partitionVectorOfDiagram N nu ↔ mu = nu := by
    constructor
    · intro h
      rw [← youngDiagram_partitionVectorOfDiagram mu hMu,
        ← youngDiagram_partitionVectorOfDiagram nu hNu, h]
    · exact congrArg (partitionVectorOfDiagram N)
  change structureCoeff (partitionVectorOfDiagram N ⊥) (partitionVectorOfDiagram N mu)
    (partitionVectorOfDiagram N nu) = _
  rw [hBot, structureCoeff, productCoeff, hOne, one_mul, Module.Basis.repr_self]
  simp [Finsupp.single_apply, hEq]

open Classical in
/-- Multiplication by the empty diagram on the right is the identity. -/
theorem stableStructureCoeff_bot_right (lam nu : YoungDiagram) :
    stableStructureCoeff lam ⊥ nu = if lam = nu then 1 else 0 := by
  rw [stableStructureCoeff_comm, stableStructureCoeff_bot_left]

/-- The diagonal coefficient of multiplication by the empty diagram on the left. -/
theorem stableStructureCoeff_bot_left_self (D : YoungDiagram) :
    stableStructureCoeff ⊥ D D = 1 := by
  rw [stableStructureCoeff_bot_left, ite_eq_left rfl]

/-- The diagonal coefficient of multiplication by the empty diagram on the right. -/
theorem stableStructureCoeff_bot_right_self (D : YoungDiagram) :
    stableStructureCoeff D ⊥ D = 1 := by
  rw [stableStructureCoeff_bot_right, ite_eq_left rfl]

/-- A nonzero stable coefficient with an empty left input has diagonal output. -/
theorem eq_of_stableStructureCoeff_bot_left_ne_zero {mu nu : YoungDiagram}
    (h : stableStructureCoeff ⊥ mu nu ≠ 0) : mu = nu := by
  classical
  rw [stableStructureCoeff_bot_left] at h
  exact (ite_ne_right_iff.mp h).1

end Macdonald

/-- All the first-order data of an identity product with an empty left input vanish. -/
theorem firstOrder_bot_left (D : YoungDiagram) : FirstOrder.diagramPhiTable ⊥ D D = 0 := by
  have h := Macdonald.stableStructureCoeff_hookLengthExponents ⊥ D D 0 (by
    rw [Macdonald.stableStructureCoeff_bot_left_self, hookProduct_zero])
  simpa [FirstOrder.hookLengthExponents] using h

/-- All the first-order data vanish when the right input is empty. -/
theorem firstOrder_bot_right (D : YoungDiagram) : FirstOrder.diagramPhiTable D ⊥ D = 0 := by
  have h := Macdonald.stableStructureCoeff_hookLengthExponents D ⊥ D 0 (by
    rw [Macdonald.stableStructureCoeff_bot_right_self, hookProduct_zero])
  simpa [FirstOrder.hookLengthExponents] using h

end QtSelection
