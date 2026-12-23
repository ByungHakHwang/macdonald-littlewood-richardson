import QtSelection.Geometry.Character.ColumnMacdonaldReciprocity
import QtSelection.Macdonald.Norm.Row

/-!
# The power-sum character of a single row

For a row the lower normalization cancels the lower factors of the
one-row generating function. Plethysm cancels the vertical cycle factors,
leaving the ordinary coinvariant cycle product at the horizontal parameter.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open QtSelection.Macdonald PartitionDivision.Macdonald MvPolynomial YoungDiagram

variable {N d : ℕ}

private theorem mem_row {n i j : ℕ} :
    (i, j) ∈ ofPartition (Nat.Partition.indiscrete n) ↔ i = 0 ∧ j < n := by
  rw [mem_iff_lt_rowLen, Macdonald.rowLen_indiscrete]
  by_cases hi : i = 0 <;> simp [hi]

private def rowCell : ℕ ↪ ℕ × ℕ :=
  ⟨fun j ↦ (0, j), fun _ _ h ↦ congrArg Prod.snd h⟩

private theorem row_cells (n : ℕ) :
    (ofPartition (Nat.Partition.indiscrete n)).cells = (Finset.range n).map rowCell := by
  ext ⟨i, j⟩
  change (i, j) ∈ ofPartition (Nat.Partition.indiscrete n) ↔ _
  rw [mem_row, Finset.mem_map]
  constructor
  · rintro ⟨rfl, hj⟩
    exact ⟨j, Finset.mem_range.mpr hj, rfl⟩
  · rintro ⟨k, hk, he⟩
    obtain rfl : k = j := congrArg Prod.snd he
    exact ⟨(congrArg Prod.fst he).symm, Finset.mem_range.mp hk⟩

private theorem row_hook {n j : ℕ} (hj : j < n) :
    hook (ofPartition (Nat.Partition.indiscrete n)) (0, j) = (n - (j + 1), 0) := by
  have hCol : (ofPartition (Nat.Partition.indiscrete n)).colLen j = 1 := by
    apply eq_of_forall_lt_iff
    intro i
    rw [← mem_iff_lt_colLen, mem_row]
    simp [hj]
  change ((ofPartition (Nat.Partition.indiscrete n)).rowLen 0 - (j + 1),
    (ofPartition (Nat.Partition.indiscrete n)).colLen j - 1) = _
  rw [Macdonald.rowLen_indiscrete, ite_eq_left rfl, hCol]

private theorem row_statistic_zero (n : ℕ) :
    diagramNStatistic (ofPartition (Nat.Partition.indiscrete n)) = 0 := by
  rw [diagramNStatistic, row_cells, Finset.sum_map]
  exact Finset.sum_eq_zero fun _ _ ↦ rfl

private theorem row_lowerProduct (n : ℕ) :
    diagramLowerProduct (ofPartition (Nat.Partition.indiscrete n)) =
      ∏ a ∈ Finset.range n, hookLower (a, 0) := by
  rw [diagramLowerProduct, row_cells, Finset.prod_map,
    ← Finset.prod_range_reflect (fun a ↦ hookLower (a, 0)) n]
  apply Finset.prod_congr rfl
  intro j hj
  have h := row_hook (Finset.mem_range.mp hj)
  change hookLower (hook (ofPartition (Nat.Partition.indiscrete n)) (0, j)) =
    hookLower (n - 1 - j, 0)
  rw [h, show n - (j + 1) = n - 1 - j by omega]

private def rowHookRatio (n : ℕ) : QTField :=
  ∏ a ∈ Finset.range n, hookRatio (a, 0)

private theorem rowHookRatio_ne_zero (n : ℕ) : rowHookRatio n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun a _ ↦ hookRatio_ne_zero (a, 0)

private theorem diagramMacdonaldP_row_succ (N n : ℕ) :
    diagramMacdonaldP (N + 1) (ofPartition (Nat.Partition.indiscrete n)) =
      macdonaldP (oneRowVector N n) := by
  have hHeight : (ofPartition (Nat.Partition.indiscrete n)).colLen 0 ≤ N + 1 := by
    by_contra! h
    have hm := (mem_iff_lt_colLen (μ := ofPartition (Nat.Partition.indiscrete n))
      (i := N + 1) (j := 0)).mpr h
    rw [mem_row] at hm
    omega
  rw [diagramMacdonaldP, ite_eq_left hHeight]
  congr 1
  ext i
  rw [partitionVectorOfDiagram_apply, Macdonald.rowLen_indiscrete, oneRowVector_apply]
  by_cases hi : i = 0
  · subst i
    rfl
  · have hv : i.val ≠ 0 := fun hzero ↦ hi (Fin.ext hzero)
    rw [ite_eq_right hv, ite_eq_right hi]

private theorem stableMacdonaldPowerCoords_row (h : d ≤ N) (ρ : d.Partition) :
    stableMacdonaldPowerCoords h (Nat.Partition.indiscrete d) ρ =
      (rowHookRatio d)⁻¹ * cauchyPartCoeff qParameter tParameter ρ := by
  rw [← stableMacdonaldPowerCoords_succ h]
  let hs := h.trans (Nat.le_succ N)
  let b := genericPowerSumBasis (N + 1) d hs
  let v := stableMacdonaldVector hs (Nat.Partition.indiscrete d)
  have hG : rowHookRatio d • v =
      ∑ r : d.Partition, cauchyPartCoeff qParameter tParameter r • b r := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, v, coe_stableMacdonaldVector, diagramMacdonaldP_row_succ,
      Submodule.coe_sum, b, genericPowerSumBasis_apply, powerSumVector]
    rw [rowHookRatio, ← macdonaldG_eq_oneRowHookProduct_smul_macdonaldP]
    exact macdonaldG_eq_sum_powerSumPart (N + 1) d qParameter tParameter one_sub_qParameter_pow_ne_zero
  have hv : v = ∑ r : d.Partition,
      ((rowHookRatio d)⁻¹ * cauchyPartCoeff qParameter tParameter r) • b r := by
    calc
      _ = (rowHookRatio d)⁻¹ • (rowHookRatio d • v) := by
        rw [smul_smul, inv_mul_cancel₀ (rowHookRatio_ne_zero d), one_smul]
      _ = _ := by rw [hG, Finset.smul_sum]; simp only [smul_smul]
  change b.repr v ρ = _
  rw [hv]
  simp [Module.Basis.repr_self, Finsupp.single_apply]

private theorem row_lower_mul_inverse_ratio (n : ℕ) :
    diagramLowerProduct (ofPartition (Nat.Partition.indiscrete n)) * (rowHookRatio n)⁻¹ =
      ∏ a ∈ Finset.range n, (1 - qParameter ^ (a + 1)) := by
  rw [row_lowerProduct, rowHookRatio, show (∏ a ∈ Finset.range n, hookRatio (a, 0)) =
    (∏ a ∈ Finset.range n, hookLower (a, 0)) / (∏ a ∈ Finset.range n, hookUpper (a, 0)) by
      simp only [hookRatio, Finset.prod_div_distrib], inv_div]
  have hL : (∏ a ∈ Finset.range n, hookLower (a, 0)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun a _ ↦ hookLower_ne_zero (a, 0)
  rw [mul_comm (∏ a ∈ Finset.range n, hookLower (a, 0)), div_mul_cancel₀ _ hL]
  simp [hookUpper_eq]

private theorem plethystic_cauchy_row (ρ : d.Partition) :
    (ρ.parts.map (plethysticCycleScale tParameter)).prod * cauchyPartCoeff qParameter tParameter ρ =
      (partitionZ ρ : QTField)⁻¹ * (ρ.parts.map (fun r ↦ 1 - qParameter ^ r)).prod⁻¹ := by
  let Q := (ρ.parts.map (fun r ↦ 1 - qParameter ^ r)).prod
  let T := (ρ.parts.map (fun r ↦ 1 - tParameter ^ r)).prod
  let z : QTField := partitionZ ρ
  have hT : T ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro hx
    obtain ⟨r, hr, he⟩ := Multiset.mem_map.mp hx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ρ.parts_pos hr).ne'
    exact one_sub_tParameter_pow_ne_zero k he
  have hNorm : powerSumPartNorm qParameter tParameter ρ = z * (Q / T) := by
    rw [powerSumPartNorm_eq_multiplicityFactor_mul,
      show partitionMultiplicityFactor ρ = partitionZ ρ from (partitionZ_eq_prod_Icc ρ).symm,
      Multiset.prod_map_div]
  have hc : cauchyPartCoeff qParameter tParameter ρ = (z * (Q / T))⁻¹ := by
    rw [← hNorm, ← cauchyPartCoeff_inv_eq_powerSumPartNorm, inv_inv]
  change (ρ.parts.map (fun r ↦ (1 - tParameter ^ r)⁻¹)).prod *
    cauchyPartCoeff qParameter tParameter ρ = z⁻¹ * Q⁻¹
  rw [Multiset.prod_map_inv, hc, mul_inv_rev, inv_div, div_eq_mul_inv]
  change T⁻¹ * ((T * Q⁻¹) * z⁻¹) = z⁻¹ * Q⁻¹
  calc
    _ = (T⁻¹ * T) * (z⁻¹ * Q⁻¹) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hT, one_mul]

/-- For a single row the modified Macdonald power-sum coordinates are the
Frobenius coordinates of the coinvariant cycle product at the horizontal parameter. -/
theorem modifiedMacdonaldCoords_row_eq_frobeniusRatio (h : d ≤ N) (ρ : d.Partition) :
    modifiedMacdonaldCoords h (Nat.Partition.indiscrete d) ρ =
      frobeniusCoefficients (columnCoinvariantTraceRatio qParameter) ρ := by
  change ((tParameter⁻¹) ^ diagramNStatistic (ofPartition (Nat.Partition.indiscrete d)) *
    diagramLowerProduct (ofPartition (Nat.Partition.indiscrete d))) *
    ((ρ.parts.map (plethysticCycleScale tParameter)).prod *
      stableMacdonaldPowerCoords h (Nat.Partition.indiscrete d) ρ) = _
  rw [row_statistic_zero, pow_zero, one_mul, stableMacdonaldPowerCoords_row]
  calc
    _ = (diagramLowerProduct (ofPartition (Nat.Partition.indiscrete d)) * (rowHookRatio d)⁻¹) *
      ((ρ.parts.map (plethysticCycleScale tParameter)).prod * cauchyPartCoeff qParameter tParameter ρ) := by
        ring
    _ = _ := by
      rw [row_lower_mul_inverse_ratio, plethystic_cauchy_row]
      unfold frobeniusCoefficients columnCoinvariantTraceRatio
      rw [div_eq_mul_inv]
      ring

end QtSelection.Geometry.Character
