import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The first-order weights

The rational functions `q^r / (1 - q^r)`, indexed by positive `r`, are linearly independent.
The proof clears the denominators of a finite relation and compares its lowest coefficient.
-/

open scoped Polynomial

namespace QtSelection.FirstOrder

/-- The rational function used to extract the hook-length components of the diagonal derivative. -/
noncomputable def weight (r : ℕ) : RatFunc ℚ :=
  RatFunc.X ^ r / (1 - RatFunc.X ^ r)

private noncomputable def denominator (r : ℕ+) : ℚ[X] :=
  1 - Polynomial.X ^ (r : ℕ)

@[simp]
private theorem denominator_coeff_zero (r : ℕ+) : (denominator r).coeff 0 = 1 := by
  have hr : (0 : ℕ) ≠ (r : ℕ) := ne_of_lt r.pos
  simp [denominator, Polynomial.coeff_X_pow, hr]

private theorem denominator_ne_zero (r : ℕ+) : denominator r ≠ 0 := by
  intro h
  have hcoeff := congrArg (fun p : ℚ[X] => p.coeff 0) h
  simp at hcoeff

/-- A positive power of the rational-function variable cannot equal one. -/
theorem one_sub_x_pow_ne_zero (r : ℕ) (hr : 0 < r) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) ≠ 0 := by
  simpa [denominator] using
    RatFunc.algebraMap_ne_zero (denominator_ne_zero (⟨r, hr⟩ : ℕ+))

/-- A finite rational linear relation among positive-index weights has all coefficients zero. -/
theorem sum_weight_eq_zero {s : Finset ℕ+} {c : ℕ+ → ℚ}
    (h : ∑ r ∈ s, (c r : RatFunc ℚ) * weight r = 0) : ∀ r ∈ s, c r = 0 := by
  classical
  by_contra! hnonzero
  let active := s.filter fun r => c r ≠ 0
  obtain ⟨witness, hmem, hc⟩ := hnonzero
  have hactive : active.Nonempty := ⟨witness, Finset.mem_filter.mpr ⟨hmem, hc⟩⟩
  let first := active.min' hactive
  obtain ⟨hfirst, hfirst_ne⟩ := Finset.mem_filter.mp (Finset.min'_mem active hactive)
  let D := ∏ r ∈ s, denominator r
  let numerator (r : ℕ+) : ℚ[X] :=
    (Polynomial.C (c r) * ∏ i ∈ s.erase r, denominator i) * Polynomial.X ^ (r : ℕ)
  have hclear (r : ℕ+) (hr : r ∈ s) :
      algebraMap ℚ[X] (RatFunc ℚ) (numerator r) =
        ((c r : RatFunc ℚ) * weight r) * algebraMap ℚ[X] (RatFunc ℚ) D := by
    let mapToRatFunc := algebraMap ℚ[X] (RatFunc ℚ)
    have hden : mapToRatFunc (denominator r) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (denominator_ne_zero r)
    have hd : D = (∏ i ∈ s.erase r, denominator i) * denominator r :=
      (Finset.prod_erase_mul s denominator hr).symm
    have hweight : weight r =
        mapToRatFunc (Polynomial.X ^ (r : ℕ)) / mapToRatFunc (denominator r) := by
      simp [weight, mapToRatFunc, denominator]
    have hscalar : mapToRatFunc (Polynomial.C (c r)) = (c r : RatFunc ℚ) := by
      exact (RatFunc.algebraMap_C _).trans (by simp)
    change mapToRatFunc (numerator r) = ((c r : RatFunc ℚ) * weight r) * mapToRatFunc D
    rw [hd, hweight]
    simp only [numerator, map_mul, hscalar]
    symm
    calc
      _ = (c r : RatFunc ℚ) *
          mapToRatFunc (∏ i ∈ s.erase r, denominator i) *
          ((mapToRatFunc (Polynomial.X ^ (r : ℕ)) / mapToRatFunc (denominator r)) *
            mapToRatFunc (denominator r)) := by ac_rfl
      _ = _ := by rw [div_mul_cancel₀ _ hden]
  have hpoly : ∑ r ∈ s, numerator r = 0 := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_sum, map_zero]
    simp_rw [Finset.sum_congr rfl hclear, ← Finset.sum_mul, h, zero_mul]
  have hcoeff : ∑ r ∈ s, (numerator r).coeff (first : ℕ) = 0 := by
    simpa only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero]
      using congrArg (fun p : ℚ[X] => p.coeff (first : ℕ)) hpoly
  have hother (r : ℕ+) (hr : r ∈ s) (hne : r ≠ first) :
      (numerator r).coeff (first : ℕ) = 0 := by
    by_cases hcr : c r = 0
    · simp [numerator, hcr]
    have hle : first ≤ r := Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hr, hcr⟩)
    have hlt : first < r := lt_of_le_of_ne hle hne.symm
    simp [numerator, Polynomial.coeff_mul_X_pow', not_le.mpr hlt]
  rw [Finset.sum_eq_single_of_mem first hfirst hother] at hcoeff
  have hone : (numerator first).coeff (first : ℕ) = c first := by
    simpa [numerator, Polynomial.coeff_C_mul, Polynomial.coeff_zero_prod]
      using Polynomial.coeff_mul_X_pow
        (Polynomial.C (c first) * ∏ i ∈ s.erase first, denominator i) (first : ℕ) 0
  exact hfirst_ne (hone ▸ hcoeff)

@[simp]
theorem weight_zero : weight 0 = 0 := by simp [weight]

/-- The relation may also include zero as an index, since its weight is zero. -/
theorem sum_weight_eq_zero_nat {s : Finset ℕ} {c : ℕ → ℚ}
    (h : ∑ r ∈ s, (c r : RatFunc ℚ) * weight r = 0) :
    ∀ r ∈ s, 0 < r → c r = 0 := by
  intro r hr hrpos
  have hpos : ∑ i ∈ s.subtype (0 < ·), (c i : RatFunc ℚ) * weight i = 0 := by
    rw [Finset.sum_subtype_eq_sum_filter (s := s) (p := fun i => 0 < i)
      (fun i => (c i : RatFunc ℚ) * weight i)]
    rw [Finset.sum_filter]
    simpa only [show ∀ i : ℕ,
      (if 0 < i then (c i : RatFunc ℚ) * weight i else 0) = (c i : RatFunc ℚ) * weight i from
        fun i => by cases i <;> simp] using h
  exact sum_weight_eq_zero (c := fun i => c i) hpos ⟨r, hrpos⟩ (Finset.mem_subtype.mpr hr)

/-- Two finite sums of the weights agree only when their positive-index coefficients agree. -/
theorem eq_of_sum_weight_eq {s : Finset ℕ} {c d : ℕ → ℚ}
    (h : (∑ r ∈ s, (c r : RatFunc ℚ) * weight r) = ∑ r ∈ s, (d r : RatFunc ℚ) * weight r) :
    ∀ r ∈ s, 0 < r → c r = d r := by
  have hzero : ∑ r ∈ s, (↑(c r - d r) : RatFunc ℚ) * weight r = 0 := by
    simp_rw [Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, h, sub_self]
  exact fun r hr hpos => sub_eq_zero.mp (sum_weight_eq_zero_nat hzero r hr hpos)

end QtSelection.FirstOrder
