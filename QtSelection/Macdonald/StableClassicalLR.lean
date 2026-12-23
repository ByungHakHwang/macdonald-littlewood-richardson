import QtSelection.Macdonald.ClassicalLR
import QtSelection.Macdonald.Stability

/-!
# Specializations of the stable Macdonald structure coefficient

The stable coefficient is computed in any alphabet containing the three diagrams.
Its two specialization values are the Littlewood–Richardson tableau count.
-/

open scoped Polynomial
open PartitionDivision.Macdonald

namespace QtSelection.Macdonald

attribute [local instance] RingHom.ker_isPrime

/-- The stable structure coefficient is regular at the origin and along the diagonal,
and both specializations are the Littlewood–Richardson coefficient. -/
theorem stableStructureCoeff_regular_with_lrCoefficient (lam mu nu : YoungDiagram) :
    ∃ o : Localization.AtPrime (RingHom.ker originSpecialization), ∃ d : DiagonalLocalRing,
      algebraMap _ CoefficientField o = stableStructureCoeff lam mu nu ∧
      algebraMap _ CoefficientField d = stableStructureCoeff lam mu nu ∧
      specializationHom originSpecialization o = (LR.coefficient lam mu nu : ℚ) ∧
      specializationHom diagonalSpecialization d = (LR.coefficient lam mu nu :
        FractionRing ℚ[X]) := by
  let n := requiredVariables lam mu nu
  have hl : lam.colLen 0 ≤ n := le_max_left _ _
  have hm : mu.colLen 0 ≤ n := le_max_of_le_right (le_max_left _ _)
  have ho : nu.colLen 0 ≤ n := le_max_of_le_right (le_max_right _ _)
  simpa only [stableStructureCoeff, n, youngDiagram_partitionVectorOfDiagram lam hl,
    youngDiagram_partitionVectorOfDiagram mu hm, youngDiagram_partitionVectorOfDiagram nu ho] using
      structureCoeff_regular_with_lrCoefficient (partitionVectorOfDiagram n lam)
        (partitionVectorOfDiagram n mu) (partitionVectorOfDiagram n nu)

/-- The Littlewood–Richardson positive cases lie in the support of the stable coefficient. -/
theorem stableStructureCoeff_ne_zero_of_lrCoefficient_pos (lam mu nu : YoungDiagram)
    (h : 0 < LR.coefficient lam mu nu) : stableStructureCoeff lam mu nu ≠ 0 := by
  let n := requiredVariables lam mu nu
  have hl : lam.colLen 0 ≤ n := le_max_left _ _
  have hm : mu.colLen 0 ≤ n := le_max_of_le_right (le_max_left _ _)
  have ho : nu.colLen 0 ≤ n := le_max_of_le_right (le_max_right _ _)
  exact structureCoeff_ne_zero_of_lrCoefficient_pos (partitionVectorOfDiagram n lam)
    (partitionVectorOfDiagram n mu) (partitionVectorOfDiagram n nu) (by
      simpa only [youngDiagram_partitionVectorOfDiagram lam hl,
        youngDiagram_partitionVectorOfDiagram mu hm, youngDiagram_partitionVectorOfDiagram nu ho]
        using h)

end QtSelection.Macdonald
