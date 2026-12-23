import QtSelection.Macdonald.Duality.StructureCoefficients
import QtSelection.Macdonald.StructureDerivative.Diagram

/-!
# Hook normalization of coefficient covariance

Convert the covariance in the actual squared norms to the covariance in
hook products, including when the output degree differs from the product.
-/

noncomputable section

namespace QtSelection.Macdonald

open YoungDiagram

/-- With the Macdonald hook norm formula, conjugating all three diagrams and
exchanging the parameters gives covariance with the exact hook factors. -/
theorem stableStructureCoeff_transpose_hook_ratio_of_norm
    (hNorm : ∀ {N d : ℕ} (h : d ≤ N) (p : d.Partition), stableMacdonaldNorm h p =
      diagramUpperProduct (ofPartition p) / diagramLowerProduct (ofPartition p))
    (lam mu nu : YoungDiagram) :
    stableStructureCoeff lam mu nu =
      swapQTParameters (stableStructureCoeff lam.transpose mu.transpose nu.transpose) *
        ((diagramLowerProduct nu / diagramUpperProduct nu) /
          (diagramLowerProduct lam / diagramUpperProduct lam)) /
          (diagramLowerProduct mu / diagramUpperProduct mu) := by
  by_cases hSize : nu.card = lam.card + mu.card
  · have hCov := stableStructureCoeff_transpose_norm_ratio (N := lam.card + mu.card) le_rfl
      (lam.toPartition rfl) (mu.toPartition rfl) (nu.toPartition hSize)
    simp only [hNorm, ofPartition_conjugate, ofPartition_toPartition] at hCov
    rw [hCov]
    field_simp [diagramLowerProduct_ne_zero, diagramUpperProduct_ne_zero]
  · have hSize' : nu.transpose.card ≠ lam.transpose.card + mu.transpose.card := by
      simpa only [card_transpose] using hSize
    rw [stableStructureCoeff_eq_zero_of_card_ne lam mu nu hSize,
      stableStructureCoeff_eq_zero_of_card_ne lam.transpose mu.transpose nu.transpose hSize',
      map_zero, zero_mul, zero_div]

end QtSelection.Macdonald
