import QtSelection.Geometry.Character.MacdonaldFormula
import QtSelection.Geometry.Character.CycleSign
import QtSelection.Geometry.Column.CurvilinearChart

/-!
# The power-sum character of a single column

The monic Macdonald polynomial of a column is elementary symmetric. Its
modified normalization at `(q,t⁻¹)` therefore has an explicit cycle product,
with the lower hooks contributing the factors `1 - t^j`.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open QtSelection.Macdonald QtSelection.Geometry.Column MvPolynomial YoungDiagram

variable {N d : ℕ}

/-- The partition underlying the actual vertical curvilinear chart. -/
def columnPartition (n : ℕ) : n.Partition :=
  (curvilinearColumnDiagram n).toPartition (curvilinearColumnIndex.{0} n).down.property

@[simp]
theorem ofPartition_columnPartition (n : ℕ) : ofPartition (columnPartition n) = curvilinearColumnDiagram n :=
  ofPartition_toPartition (curvilinearColumnIndex.{0} n).down.property

private def cell (i : ℕ) : ℕ × ℕ := (i, 0)

private def cellEmb : ℕ ↪ ℕ × ℕ := ⟨cell, fun _ _ h ↦ congrArg Prod.fst h⟩

private theorem column_cells (n : ℕ) : (curvilinearColumnDiagram n).cells = (Finset.range n).map cellEmb := rfl

private theorem column_rowLen (n i : ℕ) :
    (curvilinearColumnDiagram n).rowLen i = if i < n then 1 else 0 := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← mem_iff_lt_rowLen, mem_curvilinearColumnDiagram]
  by_cases h : i < n
  · simp [h]
  · simp [h]

private theorem column_colLen (n : ℕ) : (curvilinearColumnDiagram n).colLen 0 = n := by
  apply eq_of_forall_lt_iff
  intro i
  rw [← mem_iff_lt_colLen, mem_curvilinearColumnDiagram]
  simp

private theorem macdonald_column_eq_esymm (h : d ≤ N) :
    diagramMacdonaldP N (curvilinearColumnDiagram d) = esymm (Fin N) QTField d := by
  have hh : (curvilinearColumnDiagram d).colLen 0 ≤ N := (column_colLen d).symm ▸ h
  rw [diagramMacdonaldP, ite_eq_left hh]
  have idx : partitionVectorOfDiagram N (curvilinearColumnDiagram d) = Nat.PartitionVector.Pieri.prefixOnes d := by
    ext i
    rw [partitionVectorOfDiagram_apply, column_rowLen, Nat.PartitionVector.Pieri.prefixOnes_apply]
  rw [idx, macdonaldP_prefixOnes h]

/-- The sign associated with a partition interpreted as a multiset of cycle lengths. -/
def columnCycleSign (ρ : d.Partition) : QTField :=
  (ρ.parts.map (fun r ↦ (-1 : QTField) ^ (r - 1))).prod

private theorem neg_pow_split (r : ℕ) (hr : 0 < r) :
    -((qParameter⁻¹) ^ r) = (-qParameter⁻¹) ^ r * (-1 : QTField) ^ (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [Nat.succ_sub_one]
  change -((qParameter⁻¹) ^ (k + 1)) = (-qParameter⁻¹) ^ (k + 1) * (-1 : QTField) ^ k
  calc
    _ = (-qParameter⁻¹) * (qParameter⁻¹) ^ k := by rw [pow_succ]; ring
    _ = (-qParameter⁻¹) * ((-qParameter⁻¹) * (-1 : QTField)) ^ k := by simp
    _ = _ := by rw [mul_pow, pow_succ]; ring

private theorem cauchy_coeff_inv_parameter (ρ : d.Partition) :
    cauchyPartCoeff qParameter qParameter⁻¹ ρ =
      (-qParameter⁻¹) ^ d * (columnCycleSign ρ / (partitionZ ρ : QTField)) := by
  have hc := congrArg (fun a : QTField ↦ a⁻¹)
    (cauchyPartCoeff_inv_eq_powerSumPartNorm qParameter qParameter⁻¹ ρ)
  simp only [inv_inv] at hc
  have hZ : partitionMultiplicityFactor ρ = partitionZ ρ := (partitionZ_eq_prod_Icc ρ).symm
  rw [hc, powerSumPartNorm_eq_multiplicityFactor_mul, hZ, mul_inv_rev,
    ← Multiset.prod_map_inv, div_eq_mul_inv, ← mul_assoc, columnCycleSign,
    ← show (ρ.parts.map fun r ↦ (-qParameter⁻¹) ^ r).prod = (-qParameter⁻¹) ^ d by
      rw [multiset_prod_powers, ρ.parts_sum], ← Multiset.prod_map_mul]
  congr 1
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro r hr
  have hpos := ρ.parts_pos hr
  have hq : 1 - qParameter ^ r ≠ 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    exact one_sub_qParameter_pow_ne_zero k
  change ((1 - qParameter ^ r) / (1 - (qParameter⁻¹) ^ r))⁻¹ = _
  rw [inv_div]
  exact (powerSumWeight_invParam qParameter qParameter_ne_zero r hq).trans (neg_pow_split r hpos)

/-- The elementary symmetric polynomial has the signed power-sum coordinates. -/
theorem esymm_column_power_sum_expansion :
    esymm (Fin N) QTField d =
      ∑ ρ : d.Partition, (columnCycleSign ρ / (partitionZ ρ : QTField)) • psumPart (Fin N) QTField ρ := by
  have hq : 1 - qParameter ≠ 0 := by simpa using one_sub_qParameter_pow_ne_zero 0
  have hz : (-qParameter⁻¹) ^ d ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero qParameter_ne_zero))
  apply smul_right_injective (MvPolynomial (Fin N) QTField) hz
  dsimp only
  rw [← macdonaldG_invParam_eq_smul_esymm qParameter qParameter_ne_zero hq,
    macdonaldG_eq_sum_powerSumPart N d qParameter qParameter⁻¹ one_sub_qParameter_pow_ne_zero,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [smul_smul, cauchy_coeff_inv_parameter]

/-- The Macdonald coordinates of a column before modification are those of the
ordinary elementary symmetric function. -/
theorem stableMacdonaldPowerCoords_column (h : d ≤ N) (ρ : d.Partition) :
    stableMacdonaldPowerCoords h (columnPartition d) ρ = columnCycleSign ρ / (partitionZ ρ : QTField) := by
  classical
  let b := genericPowerSumBasis N d h
  have hv : stableMacdonaldVector h (columnPartition d) =
      ∑ τ : d.Partition, (columnCycleSign τ / (partitionZ τ : QTField)) • b τ := by
    apply Subtype.ext
    rw [coe_stableMacdonaldVector, ofPartition_columnPartition, macdonald_column_eq_esymm h]
    simpa only [Submodule.coe_sum, Submodule.coe_smul, b, genericPowerSumBasis_apply, powerSumVector]
      using (esymm_column_power_sum_expansion (N := N) (d := d))
  change b.repr (stableMacdonaldVector h (columnPartition d)) ρ = _
  rw [hv]
  simp [Module.Basis.repr_self, Finsupp.single_apply]

private theorem statistic_column (d : ℕ) :
    diagramNStatistic (curvilinearColumnDiagram d) = d * (d - 1) / 2 := by
  rw [diagramNStatistic, column_cells, Finset.sum_map]
  exact Finset.sum_range_id d

private theorem lowerProduct_column (d : ℕ) :
    diagramLowerProduct (curvilinearColumnDiagram d) = ∏ i ∈ Finset.range d, (1 - tParameter ^ (i + 1)) := by
  rw [diagramLowerProduct, column_cells, Finset.prod_map,
    ← Finset.prod_range_reflect (fun i ↦ 1 - tParameter ^ (i + 1)) d]
  apply Finset.prod_congr rfl
  intro i hi
  have h : i < d := Finset.mem_range.mp hi
  have hx : d - (i + 1) + 1 = d - 1 - i + 1 := by omega
  change hookLower (hook (curvilinearColumnDiagram d) (i, 0)) =
    1 - tParameter ^ (d - 1 - i + 1)
  simp [hookLower_eq, hook, arm, leg, column_colLen, column_rowLen, h, hx]

/-- The modified Macdonald coefficient of a single column has the hook and cycle factors
of the ordinary coinvariant character with the vertical parameter inverted. -/
theorem modifiedMacdonaldCoords_column (h : d ≤ N) (ρ : d.Partition) :
    modifiedMacdonaldCoords h (columnPartition d) ρ =
      ((tParameter⁻¹) ^ (d * (d - 1) / 2) * ∏ i ∈ Finset.range d, (1 - tParameter ^ (i + 1))) *
        (((ρ.parts.map fun r ↦ 1 - tParameter ^ r).prod)⁻¹ *
          (columnCycleSign ρ / (partitionZ ρ : QTField))) := by
  change ((tParameter⁻¹) ^ diagramNStatistic (ofPartition (columnPartition d)) *
    diagramLowerProduct (ofPartition (columnPartition d))) *
      ((ρ.parts.map (plethysticCycleScale tParameter)).prod *
        stableMacdonaldPowerCoords h (columnPartition d) ρ) = _
  rw [ofPartition_columnPartition, statistic_column, lowerProduct_column, stableMacdonaldPowerCoords_column]
  unfold plethysticCycleScale
  rw [Multiset.prod_map_inv]

end QtSelection.Geometry.Character
