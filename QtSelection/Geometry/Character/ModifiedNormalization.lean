import QtSelection.Geometry.Character.MacdonaldFormula

/-!
# One-letter normalization of modified Macdonald coordinates

Every power sum takes the value one on a single letter equal to one. The
principal specialization at `u = 0` supplies the power-sum factors, and its
cell product cancels the modification scalar.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open QtSelection.Macdonald YoungDiagram

/-- The modified Macdonald function evaluates to one on a single letter
equal to one, expressed in stable power-sum coordinates. -/
theorem sum_modifiedMacdonaldCoords_eq_one {N d : ℕ} (h : d ≤ N) (lam : d.Partition) :
    ∑ p : d.Partition, modifiedMacdonaldCoords h lam p = 1 := by
  change (∑ p : d.Partition, ((tParameter⁻¹) ^ diagramNStatistic (ofPartition lam) *
      diagramLowerProduct (ofPartition lam)) *
        ((p.parts.map (plethysticCycleScale tParameter)).prod * stableMacdonaldPowerCoords h lam p)) = 1
  have hEval : (∑ p : d.Partition, (p.parts.map (plethysticCycleScale tParameter)).prod *
      stableMacdonaldPowerCoords h lam p) = (stablePrincipalPolynomial lam).eval 0 := by
    rw [eval_stablePrincipalPolynomial_eq_sum h]
    apply Finset.sum_congr rfl
    intro p _
    rw [mul_comm]
    congr 1
    unfold plethysticPartsValue
    congr 1
    apply Multiset.map_congr rfl
    intro r hr
    simp [plethysticCycleScale, plethysticPowerValue, zero_pow (p.parts_pos hr).ne']
  rw [← Finset.mul_sum, hEval, eval_stablePrincipalPolynomial_eq_cell_form]
  simp only [cellNumerator, mul_zero, sub_zero, Finset.prod_pow_eq_pow_sum, diagramNStatistic]
  rw [inv_pow, div_eq_mul_inv, mul_mul_mul_comm,
    inv_mul_cancel₀ (pow_ne_zero _ tParameter_ne_zero),
    mul_inv_cancel₀ (diagramLowerProduct_ne_zero _), one_mul]

end QtSelection.Geometry.Character
