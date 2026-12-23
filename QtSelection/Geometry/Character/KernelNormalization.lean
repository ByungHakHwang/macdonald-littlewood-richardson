import QtSelection.Macdonald.Duality.Omega

/-!
# From the sign-Koszul cycle product to the Macdonald pairing

The Koszul cycle weight, multiplied by the square of the plethystic
substitution coefficient, is the power-sum weight up to an explicit
Laurent monomial of the total degree.
-/

namespace QtSelection.Geometry.Character

open QtSelection.Macdonald (powerSumWeight powerSumPartsWeight)

variable {K : Type*} [Field K]

/-- The contribution of a cycle to the sign-twisted Koszul character. -/
def koszulCycleWeight (q t : K) (r : ℕ) : K :=
  (-1) ^ (r - 1) * (1 - q ^ r) * (1 - (t⁻¹) ^ r)

/-- The coefficient of a power sum under alphabet division by `1 - t`. -/
def plethysticCycleScale (t : K) (r : ℕ) : K :=
  (1 - t ^ r)⁻¹

theorem cycle_weight_normalization (q t : K) {r : ℕ} (hr : 0 < r) (ht : t ≠ 0) :
    koszulCycleWeight q t r * plethysticCycleScale t r ^ 2 =
      ((-1 : K) ^ r * (t⁻¹) ^ r) * powerSumWeight q t r := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hr.ne'
  have hcancel : t ^ (r + 1) * (t⁻¹) ^ (r + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ ht, one_pow]
  have hfactor : 1 - (t⁻¹) ^ (r + 1) = -((t⁻¹) ^ (r + 1)) * (1 - t ^ (r + 1)) := by
    calc
      _ = t ^ (r + 1) * (t⁻¹) ^ (r + 1) - (t⁻¹) ^ (r + 1) := by rw [hcancel]
      _ = _ := by ring
  -- This holds without assuming `1 - t ^ (r + 1) ≠ 0`.
  have key : (1 - t ^ (r + 1)) * (1 - t ^ (r + 1))⁻¹ ^ 2 = (1 - t ^ (r + 1))⁻¹ := by
    by_cases h : 1 - t ^ (r + 1) = 0
    · simp [h]
    · field_simp
  simp only [koszulCycleWeight, plethysticCycleScale, powerSumWeight, Nat.add_sub_cancel,
    div_eq_mul_inv, hfactor]
  calc
    _ = (-1) ^ r * (1 - q ^ (r + 1)) * -(t⁻¹) ^ (r + 1) *
        ((1 - t ^ (r + 1)) * (1 - t ^ (r + 1))⁻¹ ^ 2) := by ring
    _ = _ := by rw [key]; ring

/-- Normalize the product for all the parts of a cycle partition. -/
theorem cycle_product_normalization (q t : K) (parts : Multiset ℕ) (ht : t ≠ 0)
    (hpos : ∀ r ∈ parts, 0 < r) :
    (parts.map (koszulCycleWeight q t)).prod * (parts.map (plethysticCycleScale t)).prod ^ 2 =
      ((-1 : K) ^ parts.sum * (t⁻¹) ^ parts.sum) * powerSumPartsWeight q t parts := by
  induction parts using Multiset.induction_on with
  | empty => simp [powerSumPartsWeight]
  | cons r rest ih =>
    have hr := cycle_weight_normalization q t (hpos r (Multiset.mem_cons_self ..)) ht
    have hrest := ih (fun s hs => hpos s (Multiset.mem_cons_of_mem hs))
    calc
      _ = (koszulCycleWeight q t r * plethysticCycleScale t r ^ 2) *
          ((rest.map (koszulCycleWeight q t)).prod * (rest.map (plethysticCycleScale t)).prod ^ 2) := by
        simp only [Multiset.map_cons, Multiset.prod_cons]
        ring
      _ = _ := by
        rw [hr, hrest]
        simp only [Multiset.sum_cons, pow_add, powerSumPartsWeight, Multiset.map_cons,
          Multiset.prod_cons]
        ring

end QtSelection.Geometry.Character
