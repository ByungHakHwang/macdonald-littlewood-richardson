import QtSelection.Geometry.Character.ColumnMacdonald

/-!
# The inversion of the one-column character parameter

The signed hook product from the Macdonald normalization becomes the
ordinary coinvariant cycle product after replacing `t` by `t⁻¹`.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open QtSelection.Macdonald

variable {N d : ℕ}

private theorem one_sub_inv_t_pow (r : ℕ) :
    1 - (tParameter⁻¹) ^ r = ((-1 : QTField) * (tParameter⁻¹) ^ r) * (1 - tParameter ^ r) := by
  have h : (tParameter⁻¹) ^ r * tParameter ^ r = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ tParameter_ne_zero, one_pow]
  calc
    _ = (tParameter⁻¹) ^ r * tParameter ^ r - (tParameter⁻¹) ^ r := by rw [h]
    _ = _ := by ring

private theorem cycle_denominator_inv_aux (s : Multiset ℕ) :
    (s.map fun r ↦ 1 - (tParameter⁻¹) ^ r).prod =
      (-1 : QTField) ^ s.card * (tParameter⁻¹) ^ s.sum * (s.map fun r ↦ 1 - tParameter ^ r).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.sum_cons]
    rw [ih, one_sub_inv_t_pow r, pow_succ, pow_add]
    ring

private theorem cycle_denominator_inv (ρ : d.Partition) :
    (ρ.parts.map fun r ↦ 1 - (tParameter⁻¹) ^ r).prod =
      (-1 : QTField) ^ ρ.parts.card * (tParameter⁻¹) ^ d *
        (ρ.parts.map fun r ↦ 1 - tParameter ^ r).prod := by
  rw [cycle_denominator_inv_aux, ρ.parts_sum]

private theorem column_numerator_inv (d : ℕ) :
    (∏ i ∈ Finset.range d, (1 - (tParameter⁻¹) ^ (i + 1))) =
      (-1 : QTField) ^ d * ((tParameter⁻¹) ^ (d * (d - 1) / 2) * (tParameter⁻¹) ^ d) *
        ∏ i ∈ Finset.range d, (1 - tParameter ^ (i + 1)) := by
  have h : (∑ i ∈ Finset.range d, (i + 1)) = d * (d - 1) / 2 + d := by
    calc
      _ = (∑ i ∈ Finset.range d, i) + (∑ _ ∈ Finset.range d, (1 : ℕ)) := Finset.sum_add_distrib
      _ = _ := by simp [Finset.sum_range_id]
  calc
    _ = ∏ i ∈ Finset.range d, (((-1 : QTField) * (tParameter⁻¹) ^ (i + 1)) * (1 - tParameter ^ (i + 1))) :=
      Finset.prod_congr rfl fun i _ ↦ one_sub_inv_t_pow (i + 1)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        Finset.prod_pow_eq_pow_sum, h, pow_add]

private theorem cycle_sign_mul_negOne_pow_card (s : Multiset ℕ) (hp : ∀ r ∈ s, 0 < r) :
    (s.map fun r ↦ (-1 : QTField) ^ (r - 1)).prod * (-1 : QTField) ^ s.card =
      (-1 : QTField) ^ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    have hr : 0 < r := hp r (Multiset.mem_cons_self r s)
    have hs : ∀ i ∈ s, 0 < i := fun i hi ↦ hp i (Multiset.mem_cons_of_mem hi)
    have hpow : (-1 : QTField) ^ (r - 1) * (-1) = (-1 : QTField) ^ r := by
      rw [← pow_succ, Nat.sub_add_cancel hr]
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.sum_cons]
    rw [pow_succ, pow_add]
    calc
      _ = ((-1 : QTField) ^ (r - 1) * (-1)) *
          ((s.map fun i ↦ (-1 : QTField) ^ (i - 1)).prod * (-1 : QTField) ^ s.card) := by ring
      _ = _ := by rw [hpow, ih hs]

/-- The coinvariant character cycle product at a variable value `u`. -/
def columnCoinvariantTraceRatio {K : Type*} [Field K] (u : K) (ρ : d.Partition) : K :=
  (∏ i ∈ Finset.range d, (1 - u ^ (i + 1))) / (ρ.parts.map fun r ↦ 1 - u ^ r).prod

/-- For a column the normalized Macdonald power-sum coordinates are precisely the
Frobenius coordinates of the coinvariant cycle product evaluated at `t⁻¹`. -/
theorem modifiedMacdonaldCoords_column_eq_frobeniusRatio (h : d ≤ N) (ρ : d.Partition) :
    modifiedMacdonaldCoords h (columnPartition d) ρ =
      frobeniusCoefficients (columnCoinvariantTraceRatio tParameter⁻¹) ρ := by
  let D := (ρ.parts.map fun r ↦ 1 - tParameter ^ r).prod
  let z : QTField := partitionZ ρ
  have hD : D ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro ha
    obtain ⟨r, hr, hw⟩ := Multiset.mem_map.mp ha
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ρ.parts_pos hr).ne'
    exact one_sub_tParameter_pow_ne_zero k hw
  have hDin : (ρ.parts.map fun r ↦ 1 - (tParameter⁻¹) ^ r).prod ≠ 0 := by
    rw [cycle_denominator_inv]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ (inv_ne_zero tParameter_ne_zero))) hD
  unfold frobeniusCoefficients columnCoinvariantTraceRatio
  rw [← mul_div_assoc]
  apply (eq_div_iff hDin).mpr
  rw [modifiedMacdonaldCoords_column, cycle_denominator_inv, column_numerator_inv]
  let s := columnCycleSign ρ
  let a := (tParameter⁻¹) ^ (d * (d - 1) / 2)
  let b := (tParameter⁻¹) ^ d
  let Np := ∏ i ∈ Finset.range d, (1 - tParameter ^ (i + 1))
  let sign := (-1 : QTField) ^ ρ.parts.card
  have hs : s * sign = (-1 : QTField) ^ d := by
    change (ρ.parts.map fun r ↦ (-1 : QTField) ^ (r - 1)).prod * (-1 : QTField) ^ ρ.parts.card = _
    rw [cycle_sign_mul_negOne_pow_card _ (fun _ hr ↦ ρ.parts_pos hr), ρ.parts_sum]
  change (a * Np) * (D⁻¹ * (s / z)) * (sign * b * D) = z⁻¹ * ((-1 : QTField) ^ d * (a * b) * Np)
  calc
    _ = z⁻¹ * ((s * sign) * (a * b) * Np) * (D⁻¹ * D) := by rw [div_eq_mul_inv]; ring
    _ = _ := by rw [hs, inv_mul_cancel₀ hD, mul_one]

end QtSelection.Geometry.Character
