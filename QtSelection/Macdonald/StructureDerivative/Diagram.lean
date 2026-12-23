import QtSelection.Macdonald.StructureDerivative.Theorem
import QtSelection.FirstOrder

/-!
# Stable first-order coefficients for Young diagrams

The diagonal derivative formula works on arbitrary diagram indices. Outside the
degree of the product, both the stable coefficient and its integer table vanish.
-/

noncomputable section

namespace QtSelection.Macdonald

open FirstOrder MvPolynomial PartitionDivision.Macdonald YoungDiagram

/-- The stable Macdonald structure coefficient vanishes outside the degree of the inputs. -/
theorem stableStructureCoeff_eq_zero_of_card_ne (lam mu nu : YoungDiagram)
    (h : nu.card ≠ lam.card + mu.card) : stableStructureCoeff lam mu nu = 0 := by
  let N := requiredVariables lam mu nu
  have hlam : lam.colLen 0 ≤ N := le_max_left _ _
  have hmu : mu.colLen 0 ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hnu : nu.colLen 0 ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have hcard (p : YoungDiagram) (hp : p.colLen 0 ≤ N) :
      partitionVectorDegree (partitionVectorOfDiagram N p) = p.card := by
    rw [← card_youngDiagram_eq_partitionVectorDegree, youngDiagram_partitionVectorOfDiagram p hp]
  unfold stableStructureCoeff
  apply structureCoeff_eq_zero_of_degree_ne
  change partitionVectorDegree (partitionVectorOfDiagram N nu) ≠
    partitionVectorDegree (partitionVectorOfDiagram N lam) +
      partitionVectorDegree (partitionVectorOfDiagram N mu)
  simpa only [hcard lam hlam, hcard mu hmu, hcard nu hnu] using h

/-- The stable Macdonald coefficient is regular on the diagonal and its derivative
is the weighted integer rim-hook and Littlewood–Richardson table. -/
theorem stableStructureCoeff_diagonalDerivative_diagram (lam mu nu : YoungDiagram) :
    ∃ f : DiagonalLocal,
      toParameterField f = stableStructureCoeff lam mu nu ∧
      differentiate f = -weightSum (diagramPhiTable lam mu nu) := by
  by_cases h : nu.card = lam.card + mu.card
  · simpa only [ofPartition_toPartition] using stableStructureCoeff_diagonalDerivative
      (lam.toPartition rfl) (mu.toPartition rfl) (nu.toPartition h)
  · refine ⟨0, by rw [map_zero, stableStructureCoeff_eq_zero_of_card_ne lam mu nu h], ?_⟩
    have htable : diagramPhiTable lam mu nu = 0 := by
      ext r
      simp [diagramPhi, h]
    rw [htable]
    simp [differentiate, weightSum]

/-- Any signed hook factorization of the stable coefficient has the hook-length
totals prescribed by its first-order integer table. -/
theorem stableStructureCoeff_hookLengthExponents (lam mu nu : YoungDiagram) (β : Hook →₀ ℤ)
    (h : stableStructureCoeff lam mu nu = hookProduct β) :
    diagramPhiTable lam mu nu = hookLengthExponents β := by
  obtain ⟨f, hf, hfirst⟩ := stableStructureCoeff_diagonalDerivative_diagram lam mu nu
  exact diagramPhiTable_eq_hookLengthExponents lam mu nu f β (hf.trans h) hfirst

end QtSelection.Macdonald
