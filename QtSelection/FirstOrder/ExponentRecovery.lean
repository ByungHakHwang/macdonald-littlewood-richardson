import QtSelection.FirstOrder.Replication
import QtSelection.FirstOrder.Stretched
import QtSelection.Macdonald.StructureDerivative.Diagram

/-!
# Recovering hook exponents from the stretched first-order data

A replicated hook product for the stretched triple determines its first-order
integers, and their staircase differences recover the original exponents.
-/

namespace QtSelection.DiagramTriple

/-- A replicated hook product for the stretched triple gives its exact
staircase data, using the actual diagonal derivative of the stable coefficient. -/
theorem stretchedFirstOrder_eq_of_replicatedHookProduct (T : DiagramTriple)
    (β : (ℕ × Fin (T.output.colLen 0)) →₀ ℤ)
    (hReplicated : let U := T.stretch (T.output.colLen 0)
      Macdonald.stableStructureCoeff U.left U.right U.output =
        hookProduct (replicateHookTable (T.output.colLen 0) (β.embDomain (finiteLegHook _)))) :
    T.stretchedFirstOrder = stretchedPhi β := by
  let U := T.stretch (T.output.colLen 0)
  let stretchedTable := replicateHookTable (T.output.colLen 0) (β.embDomain (finiteLegHook _))
  have hLen := Macdonald.stableStructureCoeff_hookLengthExponents U.left U.right U.output
    stretchedTable hReplicated
  change (FirstOrder.diagramPhiTable U.left U.right U.output : ℕ → ℤ) = _
  rw [hLen]
  exact funext (hookLengthExponents_replicateHookTable β)

/-- If the replication of a table `β` with bounded legs realizes the stretched stable
coefficient, then each exponent of `β` is a sum of differences of the first-order
integers of the stretched triple. -/
theorem exponent_eq_sum_of_replicatedHookProduct (T : DiagramTriple)
    (β : (ℕ × Fin (T.output.colLen 0)) →₀ ℤ)
    (hReplicated : let U := T.stretch (T.output.colLen 0)
      Macdonald.stableStructureCoeff U.left U.right U.output =
        hookProduct (replicateHookTable (T.output.colLen 0) (β.embDomain (finiteLegHook _))))
    (a : ℕ) (l : Fin (T.output.colLen 0)) :
    β (a, l) = ∑ u ∈ Finset.range (a + 1),
      (T.stretchedFirstOrder (T.output.colLen 0 * u + l + 1) -
       T.stretchedFirstOrder (T.output.colLen 0 * u + l)) := by
  rw [T.stretchedFirstOrder_eq_of_replicatedHookProduct β hReplicated,
    sum_stretchedPhi_differences]

end QtSelection.DiagramTriple
