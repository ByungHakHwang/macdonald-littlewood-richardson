import QtSelection.Geometry.Character.ColumnMacdonaldReciprocity
import QtSelection.Geometry.Column.CoinvariantTracePolynomial

/-!
# The one-column Macdonald coordinates from coinvariant traces

The coinvariant trace polynomial evaluates to the cycle ratio at the inverse
vertical parameter. Dividing by the cycle centralizer size gives the modified
Macdonald power-sum coefficient.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open QtSelection.Geometry.Column QtSelection.Macdonald

variable {N d : ℕ}

/-- The ordinary coinvariant trace at the inverse vertical parameter is the
cycle ratio of the permutation acting on it. -/
theorem eval_coinvariantTracePolynomial_eq_columnCoinvariantTraceRatio (σ : Equiv.Perm (Fin d)) :
    (coinvariantTracePolynomial QTField d σ).eval tParameter⁻¹ =
      columnCoinvariantTraceRatio tParameter⁻¹ (partitionDegreeCongr (Fintype.card_fin d) σ.partition) := by
  unfold columnCoinvariantTraceRatio
  rw [partitionDegreeCongr_parts]
  apply eval_inv_coinvariantTracePolynomial_eq_div
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (σ.partition.parts_pos hm).ne'
  exact one_sub_tParameter_pow_ne_zero k

/-- The modified Macdonald power-sum coefficient of a column equals the
graded coinvariant trace divided by the centralizer size. -/
theorem modifiedMacdonaldCoords_column_eq_coinvariantTracePolynomial (hd : d ≤ N)
    (σ : Equiv.Perm (Fin d)) :
    modifiedMacdonaldCoords hd (columnPartition d) (partitionDegreeCongr (Fintype.card_fin d) σ.partition) =
      (partitionZ σ.partition : QTField)⁻¹ * (coinvariantTracePolynomial QTField d σ).eval tParameter⁻¹ := by
  rw [modifiedMacdonaldCoords_column_eq_frobeniusRatio, frobeniusCoefficients,
    partitionDegreeCongr_partitionZ, eval_coinvariantTracePolynomial_eq_columnCoinvariantTraceRatio]

end QtSelection.Geometry.Character
