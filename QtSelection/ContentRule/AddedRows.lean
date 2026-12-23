import QtSelection.ContentRule.Enlarged
import QtSelection.ContentRule.ResidualArc
import QtSelection.ContentRule.RowPairing

/-!
# Added rows

We add `h` full rows at the top of the inputs and `2 h` full rows at the top of the output
of a triple. The new row spaces are spanned by the old vectors, extended to the added rows by
the first value of the output, by the unit vectors of the added rows whose coordinates are
arbitrary, and in some cases by the indicator vector of the added rows. This follows from the
description of the row spaces of a complementary triple, which is applied twice.

The form `E` is block triangular for this decomposition, and it is nondegenerate on the common
vectors of two row spaces that are supported on the added rows. So an upper bound of the rank of
`E` by the dimension of the intersection of the two row spaces descends from the enlarged triples
to the original ones.
-/

noncomputable section

namespace QtSelection.ContentRule

open Finset Module

section LinearAlgebra

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]

/-- A block triangular bilinear form with a nondegenerate block on `Z` has at least the rank
of the other block plus the dimension of `Z`. -/
private theorem finrank_range_add_finrank_le (E : LinearMap.BilinForm ℂ A)
    (F : LinearMap.BilinForm ℂ B) {X Y : Submodule ℂ A} {X' Y' Z : Submodule ℂ B} (θ : A →ₗ[ℂ] B)
    (hX : ∀ v ∈ X, θ v ∈ X') (hY : ∀ w ∈ Y, θ w ∈ Y') (hZX : Z ≤ X') (hZY : Z ≤ Y')
    (hθ : ∀ v ∈ X, ∀ w ∈ Y, F (θ v) (θ w) = E v w) (hZ : ∀ z ∈ Z, ∀ w ∈ Y, F z (θ w) = 0)
    (hF : ∀ z ∈ Z, (∀ z' ∈ Z, F z z' = 0) → z = 0) :
    finrank ℂ (LinearMap.range (E.domRestrict₁₂ X Y)) + finrank ℂ Z ≤
      finrank ℂ (LinearMap.range (F.domRestrict₁₂ X' Y')) := by
  let f : X × Z →ₗ[ℂ] X' := (θ.restrict hX).coprod (Submodule.inclusion hZX)
  let g := (F.domRestrict₁₂ X' Y').comp f
  have hg (p : X × Z) (y : Y') : g p y = F (θ p.1 + p.2) y := rfl
  have hker (p : X × Z) (hp : p ∈ LinearMap.ker g) (y : B) (hy : y ∈ Y') :
      F (θ p.1) y + F p.2 y = 0 := by
    rw [← LinearMap.add_apply, ← map_add]
    exact (hg p ⟨y, hy⟩).symm.trans (LinearMap.congr_fun (LinearMap.mem_ker.mp hp) _)
  let k : LinearMap.ker g →ₗ[ℂ] LinearMap.ker (E.domRestrict₁₂ X Y) :=
    ((LinearMap.fst ℂ X Z).comp (LinearMap.ker g).subtype).codRestrict _ fun p ↦
      LinearMap.mem_ker.mpr <| LinearMap.ext fun w ↦ by
        have := hker p p.2 _ (hY w w.2)
        rw [hθ _ p.1.1.2 _ w.2, hZ _ p.1.2.2 _ w.2, add_zero] at this
        exact this
  have hk : Function.Injective k := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h₁ : p.1.1 = 0 := congrArg Subtype.val hp
    have h₂ : p.1.2 = 0 := Subtype.ext <| hF _ p.1.2.2 fun z hz ↦ by
      have := hker p p.2 z (hZY hz)
      rwa [h₁, Submodule.coe_zero, map_zero, map_zero, LinearMap.zero_apply, zero_add] at this
    exact Subtype.ext (Prod.ext h₁ h₂)
  have h₁ := LinearMap.finrank_range_add_finrank_ker g
  have h₂ := LinearMap.finrank_range_add_finrank_ker (E.domRestrict₁₂ X Y)
  have h₃ := LinearMap.finrank_le_finrank_of_injective hk
  have h₄ := Submodule.finrank_mono (LinearMap.range_comp_le_range f (F.domRestrict₁₂ X' Y'))
  rw [finrank_prod] at h₁
  change finrank ℂ (LinearMap.range g) ≤ _ at h₄
  omega

/-- The dimension of a subspace is at most the sum for an image and a kernel. -/
private theorem finrank_le_add (ρ : B →ₗ[ℂ] A) {S : Submodule ℂ B} {W : Submodule ℂ A}
    (h : ∀ v ∈ S, ρ v ∈ W) :
    finrank ℂ S ≤ finrank ℂ W + finrank ℂ (S ⊓ LinearMap.ker ρ : Submodule ℂ B) := by
  have h₁ := LinearMap.finrank_range_add_finrank_ker (ρ.restrict h)
  have h₂ := Submodule.finrank_le (LinearMap.range (ρ.restrict h))
  let k : LinearMap.ker (ρ.restrict h) →ₗ[ℂ] (S ⊓ LinearMap.ker ρ : Submodule ℂ B) :=
    (S.subtype.comp (LinearMap.ker (ρ.restrict h)).subtype).codRestrict _ fun p ↦
      ⟨p.1.2, congrArg Subtype.val (LinearMap.mem_ker.mp p.2)⟩
  have h₃ := LinearMap.finrank_le_finrank_of_injective (f := k) fun p q hpq ↦
    Subtype.ext (Subtype.ext (Subtype.mk.inj hpq))
  omega

end LinearAlgebra

section Values

variable {N : ℕ}

/-- The value of a vector at a row, extended by zero. -/
private def value (r : Role) (i : ℕ) : (Role × Fin N → ℂ) →ₗ[ℂ] ℂ :=
  if h : i < N then LinearMap.proj (r, ⟨i, h⟩) else 0

private theorem value_of_lt {r : Role} {i : ℕ} (h : i < N) (w : Role × Fin N → ℂ) :
    value r i w = w (r, ⟨i, h⟩) := by
  rw [value, dite_eq_left h]; rfl

private theorem value_of_le {r : Role} {i : ℕ} (h : N ≤ i) (w : Role × Fin N → ℂ) :
    value r i w = 0 := by
  rw [value, dite_eq_right (not_lt_of_ge h)]; rfl

private theorem value_coe (p : Role × Fin N) (w : Role × Fin N → ℂ) :
    value p.1 p.2 w = w p := value_of_lt p.2.2 w

/-- The difference of the values of a vector at a row and at its predecessor. -/
private def step (w : Role × Fin N → ℂ) (r : Role) (i : ℕ) : ℂ :=
  value r i w - if r = .output then value .output (i + 1) w else
    if i = 0 then value .output 0 w else value r (i - 1) w

private theorem rowForm_eq_sum (v w : Role × Fin N → ℂ) :
    rowForm rowPosition ℂ v w = ∑ r, ∑ i ∈ range N, value r i v * step w r i := by
  rw [rowForm_rowPosition, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range fun i ↦ value r i v * step w r i]
  refine sum_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
  have h : step w r i = value r i w - rowBefore w (r, ⟨i, hi⟩) := by
    cases r with
    | output =>
      by_cases h : i + 1 < N
      · simp [step, rowBefore, h, value_of_lt]
      · simp [step, rowBefore, h, value_of_le (not_lt.mp h)]
    | left | right =>
      by_cases h : i = 0
      · simp [step, rowBefore, h, value_of_lt (h ▸ hi)]
      · simp [step, rowBefore, h, value_of_lt (show i - 1 < N by omega)]
  rw [h, value_of_lt hi, value_of_lt hi]

private theorem sum_ite_row (f : Role → ℕ → ℂ) (r : Role) {j : ℕ} (h : N ≤ j → f r j = 0) :
    ∑ r', ∑ k ∈ range N, (if r' = r ∧ k = j then f r' k else 0) = f r j := by
  rw [Fintype.sum_eq_single r fun r' hr ↦ sum_eq_zero fun k _ ↦ ite_eq_right fun h ↦ hr h.1]
  simp only [true_and, sum_ite_eq', mem_range]
  exact ite_eq_left_iff.mpr fun hj ↦ (h (not_lt.mp hj)).symm

/-- The form with a unit vector in the second entry. -/
private theorem rowForm_single (v : Role × Fin N → ℂ) (r : Role) {i : ℕ} (hi : 0 < i)
    (hN : i < N) : rowForm rowPosition ℂ v (Pi.single (r, ⟨i, hN⟩) 1) =
      value r i v - value r (if r = .output then i - 1 else i + 1) v := by
  have h (r' : Role) (k : ℕ) : value r' k (Pi.single (r, ⟨i, hN⟩) 1 : Role × Fin N → ℂ) =
      if r' = r ∧ k = i then 1 else 0 := by
    rcases lt_or_ge k N with hk | hk
    · rw [value_of_lt hk, Pi.single_apply]
      simp only [Prod.ext_iff, Fin.ext_iff]
    · rw [value_of_le hk, ite_eq_right (by omega)]
  have h₁ (r' : Role) (k : ℕ) : value r' k v * step (Pi.single (r, ⟨i, hN⟩) 1) r' k =
      (if r' = r ∧ k = i then value r' k v else 0) -
        if r' = r ∧ k = (if r = .output then i - 1 else i + 1) then value r' k v else 0 := by
    simp only [step, h]
    by_cases hr : r' = r
    · subst hr
      by_cases hr : r' = .output
      · subst hr
        simp only [true_and, ite_true, show k = i - 1 ↔ k + 1 = i by omega, mul_sub, mul_ite,
          mul_one, mul_zero]
      · simp only [true_and, hr, ite_false, show k = i + 1 ↔ k ≠ 0 ∧ k - 1 = i by omega,
          mul_sub, mul_ite, mul_one, mul_zero]
        by_cases hk : k = 0
        · simp [hk, hi.ne]
        · simp [hk]
    · have : ¬ (.output = r ∧ 0 = i) := by omega
      simp only [hr, false_and, ite_false, this, sub_zero]
      split_ifs with h₁ h₂
      · rw [h₁, h₂.1] at hr
        exact absurd rfl hr
      all_goals simp
  simp only [rowForm_eq_sum, h₁, sum_sub_distrib]
  rw [sum_ite_row (fun r k ↦ value r k v) r fun h ↦ value_of_le h v,
    sum_ite_row (fun r k ↦ value r k v) r fun h ↦ value_of_le h v]

end Values

section Extension

variable {N' N : ℕ} {t : Role → ℕ}

/-- Rows are added at the top, and their values are the first value of the output. -/
private def addRows (N : ℕ) (t : Role → ℕ) : (Role × Fin N' → ℂ) →ₗ[ℂ] (Role × Fin N → ℂ) :=
  LinearMap.pi fun p ↦ if p.2 < t p.1 then value .output 0 else value p.1 (p.2 - t p.1)

/-- The added rows are removed. -/
private def dropRows (N' : ℕ) (t : Role → ℕ) : (Role × Fin N → ℂ) →ₗ[ℂ] (Role × Fin N' → ℂ) :=
  LinearMap.pi fun p ↦ value p.1 (p.2 + t p.1)

/-- The indicator vector of the added rows. -/
private def addedRows (N : ℕ) (t : Role → ℕ) : Role × Fin N → ℂ :=
  fun p ↦ if p.2 < t p.1 then 1 else 0

private theorem value_addRows (ht : ∀ r, t r < N) {w : Role × Fin N' → ℂ}
    (hw : ∀ r i, N ≤ i + t r → value r i w = 0) (r : Role) (i : ℕ) :
    value r i (addRows N t w) = if i < t r then value .output 0 w else value r (i - t r) w := by
  have := ht r
  rcases lt_or_ge i N with hi | hi
  · rw [value_of_lt hi]
    change (if i < t r then value .output 0 else value r (i - t r)) w = _
    split_ifs <;> rfl
  · rw [value_of_le hi, ite_eq_right (by omega), hw _ _ (by omega)]

private theorem value_addedRows (ht : ∀ r, t r < N) (r : Role) (i : ℕ) :
    value r i (addedRows N t) = if i < t r then 1 else 0 := by
  have := ht r
  rcases lt_or_ge i N with hi | hi
  · rw [value_of_lt hi]; rfl
  · rw [value_of_le hi, ite_eq_right (by omega)]

private theorem step_addRows_of_lt (h₀ : ∀ r, 0 < t r) (ht : ∀ r, t r < N) {w : Role × Fin N' → ℂ}
    (hw : ∀ r i, N ≤ i + t r → value r i w = 0) {r : Role} {i : ℕ} (hi : i < t r) :
    step (addRows N t w) r i = 0 := by
  simp only [step, value_addRows ht hw, hi, h₀, ite_true]
  by_cases hr : r = .output
  · subst hr
    simp only [ite_true]
    split_ifs
    · exact sub_self _
    · rw [show i + 1 - t .output = 0 by omega, sub_self]
  · simp only [hr, ite_false, show i - 1 < t r by omega, ite_true, ite_self, sub_self]

private theorem step_addRows_add (h₀ : ∀ r, 0 < t r) (ht : ∀ r, t r < N) {w : Role × Fin N' → ℂ}
    (hw : ∀ r i, N ≤ i + t r → value r i w = 0) (r : Role) (i : ℕ) :
    step (addRows N t w) r (i + t r) = step w r i := by
  have h := h₀ r
  simp only [step, value_addRows ht hw, h₀, ite_true, show ¬ i + t r < t r by omega,
    show ¬ i + t r = 0 by omega, ite_false, Nat.add_sub_cancel]
  by_cases hr : r = .output
  · subst hr
    simp only [ite_true, show ¬ i + t .output + 1 < t .output by omega, ite_false,
      show i + t .output + 1 - t .output = i + 1 by omega]
  · simp only [hr, ite_false]
    by_cases hi : i = 0
    · simp only [hi, ite_true, show 0 + t r - 1 < t r by omega]
    · simp only [hi, ite_false, show ¬ i + t r - 1 < t r by omega,
        show i + t r - 1 - t r = i - 1 by omega]

/-- The form does not change if both vectors are extended to the added rows. -/
private theorem rowForm_addRows (h₀ : ∀ r, 0 < t r) (ht : ∀ r, t r < N)
    {v w : Role × Fin N' → ℂ} (hv : ∀ r i, N ≤ i + t r → value r i v = 0)
    (hw : ∀ r i, N ≤ i + t r → value r i w = 0) :
    rowForm rowPosition ℂ (addRows N t v) (addRows N t w) = rowForm rowPosition ℂ v w := by
  rw [rowForm_eq_sum, rowForm_eq_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  have hr := ht r
  rw [show N = t r + (N - t r) by omega, sum_range_add, ← show N = t r + (N - t r) by omega,
    sum_eq_zero fun i hi ↦ by
      rw [step_addRows_of_lt h₀ ht hw (mem_range.mp hi), mul_zero], zero_add]
  have h (i : ℕ) : value r (t r + i) (addRows N t v) * step (addRows N t w) r (t r + i) =
      value r i v * step w r i := by
    rw [add_comm, step_addRows_add h₀ ht hw, value_addRows ht hv, ite_eq_right (by omega),
      Nat.add_sub_cancel]
  simp only [h]
  rcases le_total (N - t r) N' with hN | hN
  · refine sum_subset (range_mono hN) fun i _ hi ↦ ?_
    rw [hv r i (by simp only [mem_range] at hi; omega), zero_mul]
  · refine (sum_subset (range_mono hN) fun i _ hi ↦ ?_).symm
    rw [value_of_le (by simpa using hi), zero_mul]

/-- Vectors on the added rows are orthogonal to the extended vectors. -/
private theorem rowForm_addRows_right (h₀ : ∀ r, 0 < t r) (ht : ∀ r, t r < N)
    {z : Role × Fin N → ℂ} (hz : ∀ r i, t r ≤ i → value r i z = 0) {w : Role × Fin N' → ℂ}
    (hw : ∀ r i, N ≤ i + t r → value r i w = 0) :
    rowForm rowPosition ℂ z (addRows N t w) = 0 := by
  rw [rowForm_eq_sum]
  refine sum_eq_zero fun r _ ↦ sum_eq_zero fun i _ ↦ ?_
  rcases lt_or_ge i (t r) with hi | hi
  · rw [step_addRows_of_lt h₀ ht hw hi, mul_zero]
  · rw [hz r i hi, zero_mul]

private theorem rowForm_addedRows (h₀ : ∀ r, 0 < t r) (ht : ∀ r, t r < N)
    {z : Role × Fin N → ℂ} (hz : ∀ r i, t r ≤ i → value r i z = 0) :
    rowForm rowPosition ℂ z (addedRows N t) = value .output (t .output - 1) z := by
  have h (r : Role) (k : ℕ) : value r k z * step (addedRows N t) r k =
      if r = .output ∧ k = t .output - 1 then value r k z else 0 := by
    have := h₀ r
    rcases lt_or_ge k (t r) with hk | hk
    · simp only [step, value_addedRows ht, hk, h₀, ite_true]
      by_cases hr : r = .output
      · subst hr
        simp only [ite_true, true_and, show k + 1 < t .output ↔ ¬ k = t .output - 1 by omega]
        split_ifs <;> simp
      · simp [hr, show k - 1 < t r by omega]
    · rw [hz r k hk, zero_mul, ite_self]
  simp only [rowForm_eq_sum, h]
  exact sum_ite_row (fun r k ↦ value r k z) .output fun h ↦ value_of_le h z

/-- The space `X'` arises from `X` by adding `t r` rows at the top of the diagram `r`. The values
at the rows in `A` are arbitrary, and the values at the other added rows are equal. If `P` does
not hold, then they are also equal to the first old value of the output. -/
private structure IsExtension (t : Role → ℕ) (A : Role × Fin N → Prop) (P : Prop)
    (X : Submodule ℂ (Role × Fin N' → ℂ)) (X' : Submodule ℂ (Role × Fin N → ℂ)) : Prop where
  vanish : ∀ w ∈ X, ∀ r i, N ≤ i + t r → value r i w = 0
  vanish' : ∀ v ∈ X', ∀ r i, N' + t r ≤ i → value r i v = 0
  congr : ∀ v ∈ X', ∀ v', (∀ p, ¬ A p → v' p = v p) → v' ∈ X'
  pos : ∀ r (i : Fin N), A (r, i) → i < t r → 0 < i.val
  add : ∀ w ∈ X, addRows N t w ∈ X'
  drop : ∀ v ∈ X', dropRows N' t v ∈ X
  added : ∀ v ∈ X', ∀ r (i : Fin N), i < t r → ¬ A (r, i) → v (r, i) = value .output 0 v
  indicator : P → addedRows N t ∈ X'
  first : ∀ v ∈ X', ¬ P → value .output (t .output) v = value .output 0 v

variable {A B : Role × Fin N → Prop} {P Q : Prop} {X Y : Submodule ℂ (Role × Fin N' → ℂ)}
  {X' Y' : Submodule ℂ (Role × Fin N → ℂ)}

private theorem IsExtension.value_eq_zero (hX : IsExtension t A P X X') {z : Role × Fin N → ℂ}
    (hz : z ∈ X') (h : dropRows N' t z = 0) {r : Role} {i : ℕ} (hi : t r ≤ i) :
    value r i z = 0 := by
  rcases lt_or_ge i (N' + t r) with h' | h'
  · have : value r (i - t r + t r) z = 0 := congrFun h (r, ⟨i - t r, by omega⟩)
    rwa [Nat.sub_add_cancel hi] at this
  · exact hX.vanish' z hz r i h'

/-- The form is nondegenerate on the common vectors that vanish at the old rows. -/
private theorem IsExtension.eq_zero (h₀ : ∀ r, 0 < t r) (ht : ∀ r, t r < N)
    (hX : IsExtension t A P X X') (hY : IsExtension t B Q Y Y') {z : Role × Fin N → ℂ}
    (hz : z ∈ X' ⊓ Y' ⊓ LinearMap.ker (dropRows N' t))
    (h : ∀ z' ∈ X' ⊓ Y' ⊓ LinearMap.ker (dropRows N' t), rowForm rowPosition ℂ z z' = 0) :
    z = 0 := by
  obtain ⟨⟨hzX, hzY⟩, hz₀⟩ := hz
  have old {r : Role} {i : ℕ} : t r ≤ i → value r i z = 0 := hX.value_eq_zero hzX hz₀
  have next {r : Role} {i : ℕ} (hi : i < t r) : value r i z = value .output 0 z ∨
      0 < i ∧ value r i z = value r (if r = .output then i - 1 else i + 1) z := by
    have hN := hi.trans (ht r)
    by_cases hA : A (r, ⟨i, hN⟩)
    · by_cases hB : B (r, ⟨i, hN⟩)
      · have hi₀ : 0 < i := hX.pos _ _ hA hi
        refine .inr ⟨hi₀, sub_eq_zero.mp ?_⟩
        rw [← rowForm_single z r hi₀ hN]
        refine h _ ⟨⟨hX.congr 0 (zero_mem _) _ fun p hp ↦ ?_,
          hY.congr 0 (zero_mem _) _ fun p hp ↦ ?_⟩, funext fun p ↦ ?_⟩
        · exact Pi.single_eq_of_ne (by rintro rfl; exact hp hA) _
        · exact Pi.single_eq_of_ne (by rintro rfl; exact hp hB) _
        · change value p.1 (p.2 + t p.1) _ = 0
          rcases lt_or_ge (p.2 + t p.1) N with hp | hp
          · rw [value_of_lt hp]
            refine Pi.single_eq_of_ne (fun h ↦ ?_) _
            simp only [Prod.ext_iff, Fin.ext_iff] at h
            rw [h.1] at h
            omega
          · exact value_of_le hp _
      · exact .inl ((value_of_lt hN z).trans (hY.added z hzY r _ hi hB))
    · exact .inl ((value_of_lt hN z).trans (hX.added z hzX r _ hi hA))
  have hO (i : ℕ) (hi : i < t .output) : value .output i z = value .output 0 z := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rcases next hi with h | h
      · exact h
      · exact h.2.trans (ih (Nat.lt_of_succ_lt hi))
  have hu : value .output 0 z = 0 := by
    by_cases hP : P
    · by_cases hQ : Q
      · have := h₀ .output
        rw [← hO (t .output - 1) (by omega),
          ← rowForm_addedRows h₀ ht fun r i hi ↦ old hi]
        refine h _ ⟨⟨hX.indicator hP, hY.indicator hQ⟩, funext fun p ↦ ?_⟩
        exact (value_addedRows ht _ _).trans (ite_eq_right (by omega))
      · rw [← hY.first z hzY hQ, old le_rfl]
    · rw [← hX.first z hzX hP, old le_rfl]
  have hI {r : Role} (m i : ℕ) (hm : t r - i = m) : value r i z = 0 := by
    induction m generalizing i with
    | zero => exact old (by omega)
    | succ m ih =>
      have hi : i < t r := by omega
      by_cases hr : r = .output
      · subst hr
        rw [hO i hi, hu]
      · rcases next hi with h | h
        · rw [h, hu]
        · rw [h.2, ite_eq_right hr, ih (i + 1) (by omega)]
  exact funext fun p ↦ (value_coe p z).symm.trans (hI _ _ rfl)

/-- The rank inequality for the extended spaces implies the one for the original spaces. -/
private theorem IsExtension.finrank_le (h₀ : ∀ r, 0 < t r) (ht : ∀ r, t r < N)
    (hX : IsExtension t A P X X') (hY : IsExtension t B Q Y Y')
    (h : finrank ℂ (LinearMap.range ((rowForm (rowPosition (N := N)) ℂ).domRestrict₁₂ X' Y')) ≤
      finrank ℂ (X' ⊓ Y' : Submodule ℂ (Role × Fin N → ℂ))) :
    finrank ℂ (LinearMap.range ((rowForm (rowPosition (N := N')) ℂ).domRestrict₁₂ X Y)) ≤
      finrank ℂ (X ⊓ Y : Submodule ℂ (Role × Fin N' → ℂ)) := by
  have h₁ := finrank_range_add_finrank_le (rowForm (rowPosition (N := N')) ℂ)
    (rowForm (rowPosition (N := N)) ℂ) (Z := X' ⊓ Y' ⊓ LinearMap.ker (dropRows N' t))
    (addRows N t) hX.add hY.add (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)
    (fun v hv w hw ↦ rowForm_addRows h₀ ht (hX.vanish v hv) (hY.vanish w hw))
    (fun z hz w hw ↦ rowForm_addRows_right h₀ ht
      (fun r i hi ↦ hX.value_eq_zero hz.1.1 hz.2 hi) (hY.vanish w hw))
    fun z hz h ↦ hX.eq_zero h₀ ht hY hz h
  have h₂ := finrank_le_add (dropRows N' t) (S := X' ⊓ Y') (W := X ⊓ Y)
    fun v hv ↦ ⟨hX.drop v hv.1, hY.drop v hv.2⟩
  omega

end Extension

section RowSpaces

open Geometry.MonomialTangent Geometry.Replication

variable {T : DiagramTriple} {V : Submodule ℂ (DiagramTangentFamily ℂ T.diagram)}
  {N N' l j : ℕ}

private theorem rowLen_eq_zero {η : YoungDiagram} {i : ℕ} (h : η.colLen 0 ≤ i) :
    η.rowLen i = 0 := by
  by_contra h'
  have := YoungDiagram.mem_iff_lt_colLen.mp
    (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h'))
  omega

private theorem value_eq_zero {w : Role × Fin N → ℂ} (hw : w ∈ rowSpace ℂ T V N l j) {r : Role}
    {i : ℕ} (h : (T.diagram r).rowLen i < j) : value r i w = 0 := by
  obtain ⟨φ, -, hφ⟩ := hw
  rcases lt_or_ge i N with hi | hi
  · rw [value_of_lt hi, hφ (r, ⟨i, hi⟩) ((Nat.sub_le _ _).trans_lt h)]
    exact rowReading_of_not_eligible _ _ _ _ _ fun he ↦ absurd he.1 (not_le_of_gt h)
  · exact value_of_le hi w

private theorem rowSpace_congr {v w : Role × Fin N → ℂ} (hv : v ∈ rowSpace ℂ T V N l j)
    (h : ∀ p : Role × Fin N,
      ¬ j ≤ (T.diagram p.1).rowLen p.2 - (T.diagram p.1).rowLen (p.2 + l) → w p = v p) :
    w ∈ rowSpace ℂ T V N l j := by
  obtain ⟨φ, hφ, hv⟩ := hv
  exact ⟨φ, hφ, fun p hp ↦ (h p (not_le_of_gt hp)).trans (hv p hp)⟩

/-- The row spaces do not depend on the number of empty rows. -/
private theorem exists_resize (hN : ∀ r, (T.diagram r).colLen 0 ≤ N)
    (hN' : ∀ r, (T.diagram r).colLen 0 ≤ N') (hj : 1 ≤ j) {w : Role × Fin N → ℂ}
    (hw : w ∈ rowSpace ℂ T V N l j) :
    ∃ w' ∈ rowSpace ℂ T V N' l j, ∀ r i, value r i w' = value r i w := by
  have h₀ {r : Role} {i : ℕ} (h : N ≤ i ∨ N' ≤ i) : (T.diagram r).rowLen i < j := by
    rw [rowLen_eq_zero (h.elim (hN r).trans (hN' r).trans)]
    exact hj
  refine ⟨fun p ↦ value p.1 p.2 w, ?_, fun r i ↦ ?_⟩
  · obtain ⟨φ, hφ, hv⟩ := id hw
    refine ⟨φ, hφ, fun p hp ↦ ?_⟩
    rcases lt_or_ge p.2.val N with hi | hi
    · exact (value_of_lt hi w).trans (hv (p.1, ⟨p.2, hi⟩) hp)
    · exact (value_of_le hi w).trans (rowReading_of_not_eligible _ _ _ _ _
        fun he ↦ absurd he.1 (not_le_of_gt (h₀ (.inl hi)))).symm
  · rcases lt_or_ge i N' with hi | hi
    · exact value_of_lt hi _
    · rw [value_of_le hi, value_eq_zero hw (h₀ (.inr hi))]

end RowSpaces

section Enlarged

variable {U : DiagramTriple} {d n h l j N : ℕ}

private theorem rectangleHeight_add (r : Role) : rectangleHeight (n + h) (n + h) r =
    rectangleHeight n n r + rectangleHeight h h r := by
  cases r <;> simp only [rectangleHeight]
  omega

private theorem le_rectangleHeight (r : Role) : h ≤ rectangleHeight h h r ∧
    rectangleHeight h h r ≤ 2 * h := by
  cases r <;> simp only [rectangleHeight] <;> omega

/-- The added rows have length `d`. -/
private theorem rowLen_enlargedTriple_of_lt (r : Role) {i : ℕ} (hi : i < rectangleHeight h h r) :
    ((enlargedTriple d n h U).diagram r).rowLen i = d := by
  have := rectangleHeight_add (n := n) (h := h) r
  rw [enlargedTriple, rowLen_complementTriple _ _ (by omega),
    rowLen_complementTriple_eq_zero _ _ (by omega), Nat.sub_zero]

/-- The lengths of the old rows do not change. -/
private theorem rowLen_enlargedTriple_add (hd : ∀ r, (U.diagram r).rowLen 0 ≤ d)
    (hn : ∀ r, (U.diagram r).colLen 0 ≤ rectangleHeight n n r) (r : Role) (i : ℕ) :
    ((enlargedTriple d n h U).diagram r).rowLen (i + rectangleHeight h h r) =
      (U.diagram r).rowLen i := by
  have h₁ := rectangleHeight_add (n := n) (h := h) r
  have h₂ := ((U.diagram r).rowLen_anti 0 i (Nat.zero_le _)).trans (hd r)
  rcases lt_or_ge i (rectangleHeight n n r) with hi | hi
  · rw [enlargedTriple, rowLen_complementTriple _ _ (by omega),
      rowLen_complementTriple _ _ (by omega), h₁, show rectangleHeight n n r - 1 -
        (rectangleHeight n n r + rectangleHeight h h r - 1 - (i + rectangleHeight h h r)) = i by
          omega]
    omega
  · rw [enlargedTriple, rowLen_complementTriple_eq_zero _ _ (by omega),
      rowLen_eq_zero ((hn r).trans hi)]

/-- Two successive reflections do not change the values at the old rows, and the values at the
added rows are arbitrary or equal to the constant of the reflections. -/
private theorem reflect_twice (hd : ∀ r, (U.diagram r).rowLen 0 ≤ d)
    (hn : ∀ r, (U.diagram r).colLen 0 + l < rectangleHeight n n r) (hj : 1 ≤ j)
    (hN : 2 * (n + h) ≤ N) {w w' w'' : Role × Fin N → ℂ} {u : ℂ}
    (hw : w ∈ rowSpace ℂ U (graphTangentSpace U) N l j)
    (hw' : w' ∈ rowSpace ℂ (complementTriple d n n U)
      (graphTangentSpace (complementTriple d n n U)) N l j)
    (hw'' : w'' ∈ rowSpace ℂ (enlargedTriple d n h U)
      (graphTangentSpace (enlargedTriple d n h U)) N l j)
    (h₁ : ∀ r (i i' : Fin N), i + i' + l + 1 = rectangleHeight n n r → w (r, i) + w' (r, i') = u)
    (h₂ : ∀ r (i i' : Fin N), i + i' + l + 1 = rectangleHeight (n + h) (n + h) r →
      w' (r, i) + w'' (r, i') = u) :
    (∀ r i, value r (i + rectangleHeight h h r) w'' = value r i w) ∧
      ∀ r (i : Fin N), i < rectangleHeight h h r →
        ¬ j ≤ ((enlargedTriple d n h U).diagram r).rowLen i -
          ((enlargedTriple d n h U).diagram r).rowLen (i + l) → w'' (r, i) = u := by
  have hn' (r : Role) := (Nat.le_add_right _ l).trans (hn r).le
  constructor
  · intro r i
    have h₃ := rectangleHeight_add (n := n) (h := h) r
    have h₄ := le_rectangleHeight (h := n + h) r
    rcases lt_or_ge (i + l) (rectangleHeight n n r) with hi | hi
    · have h₅ := h₁ r ⟨i, by omega⟩ ⟨rectangleHeight n n r - l - 1 - i, by omega⟩
        (by simp only; omega)
      have h₆ := h₂ r ⟨rectangleHeight n n r - l - 1 - i, by omega⟩
        ⟨i + rectangleHeight h h r, by omega⟩ (by simp only; omega)
      rw [value_of_lt (by omega), value_of_lt (by omega)]
      linear_combination h₆ - h₅
    · have h₅ : (U.diagram r).rowLen i < j := by
        have := hn r
        rw [rowLen_eq_zero (by omega)]
        exact hj
      rw [value_eq_zero hw h₅,
        value_eq_zero hw'' ((rowLen_enlargedTriple_add hd hn' r i).trans_lt h₅)]
  · intro r i hi hA
    have h₃ := rectangleHeight_add (n := n) (h := h) r
    have h₄ := le_rectangleHeight (h := n + h) r
    have h₅ := hn r
    rw [rowLen_enlargedTriple_of_lt r hi] at hA
    have h₆ := h₂ r ⟨rectangleHeight (n + h) (n + h) r - l - 1 - i, by omega⟩ i
      (by simp only; omega)
    have h₇ : w' (r, ⟨rectangleHeight (n + h) (n + h) r - l - 1 - i, by omega⟩) = 0 := by
      refine (value_of_lt _ w').symm.trans (value_eq_zero hw' ?_)
      rcases lt_or_ge (i + l) (rectangleHeight h h r) with hl | hl
      · rw [rowLen_complementTriple_eq_zero _ _ (by omega)]
        exact hj
      · rw [rowLen_complementTriple _ _ (by omega), show rectangleHeight n n r - 1 -
          (rectangleHeight (n + h) (n + h) r - l - 1 - i) = i + l - rectangleHeight h h r by omega,
          ← rowLen_enlargedTriple_add (h := h) hd hn', Nat.sub_add_cancel hl]
        exact lt_of_not_ge hA
    rwa [h₇, zero_add] at h₆

variable (hComplement : ∀ {T : DiagramTriple} {d a b l j N : ℕ},
  LR.coefficient T.left T.right T.output = 1 → (∀ r, (T.diagram r).rowLen 0 ≤ d) →
  (∀ r, (T.diagram r).colLen 0 ≤ rectangleHeight a b r) → l < a → l < b → a + b ≤ N →
  1 ≤ j → j ≤ d → ∀ w ∈ rowSpace ℂ T (graphTangentSpace T) N l j, ∀ u : ℂ,
  (d - T.output.rowLen l < j → ∀ i : Fin N, i.val = 0 → w (.output, i) = u) →
  ∃ w' ∈ rowSpace ℂ (complementTriple d a b T) (graphTangentSpace (complementTriple d a b T))
      N l j,
    (d - (complementTriple d a b T).output.rowLen l < j →
      ∀ i : Fin N, i.val = 0 → w' (.output, i) = u) ∧
    ∀ r (i i' : Fin N), i + i' + l + 1 = rectangleHeight a b r → w (r, i) + w' (r, i') = u)

include hComplement

/-- A vector of a row space of the triple extends to the added rows. -/
private theorem exists_extend (hOne : LR.coefficient U.left U.right U.output = 1)
    (hd : ∀ r, (U.diagram r).rowLen 0 ≤ d)
    (hn : ∀ r, (U.diagram r).colLen 0 + l < rectangleHeight n n r) (hl : l < n)
    (hN : 2 * (n + h) ≤ N) (hj : 1 ≤ j) (hjd : j ≤ d) {w : Role × Fin N → ℂ}
    (hw : w ∈ rowSpace ℂ U (graphTangentSpace U) N l j) (u : ℂ)
    (hu : ¬ j ≤ d - U.output.rowLen l → value .output 0 w = u) :
    ∃ v ∈ rowSpace ℂ (enlargedTriple d n h U) (graphTangentSpace (enlargedTriple d n h U)) N l j,
      (∀ r i, value r (i + rectangleHeight h h r) v = value r i w) ∧
      ∀ r (i : Fin N), i < rectangleHeight h h r →
        ¬ j ≤ ((enlargedTriple d n h U).diagram r).rowLen i -
          ((enlargedTriple d n h U).diagram r).rowLen (i + l) → v (r, i) = u := by
  have hn' (r : Role) := (Nat.le_add_right _ l).trans (hn r).le
  obtain ⟨w', hw', hu', h₁⟩ := hComplement hOne hd hn' hl hl (by omega) hj hjd w hw u
    fun hP i hi ↦ by
      rw [← hu (not_le_of_gt hP), ← value_coe (.output, i) w, hi]
  obtain ⟨w'', hw'', -, h₂⟩ := hComplement (a := n + h) (b := n + h)
    ((coefficient_complementTriple hn' hd).trans hOne)
    (fun r ↦ rowLen_complementTriple_le U r 0)
    (fun r ↦ (colLen_complementTriple_le U r 0).trans
      ((Nat.le_add_right _ _).trans_eq (rectangleHeight_add r).symm))
    (by omega) (by omega) (by omega) hj hjd w' hw' u hu'
  exact ⟨w'', hw'', reflect_twice hd hn hj hN hw hw' hw'' h₁ h₂⟩

/-- A vector of a row space of the enlarged triple restricts to the old rows. -/
private theorem exists_restrict (hOne : LR.coefficient U.left U.right U.output = 1)
    (hd : ∀ r, (U.diagram r).rowLen 0 ≤ d)
    (hn : ∀ r, (U.diagram r).colLen 0 + l < rectangleHeight n n r) (hl : l < n)
    (hN : 2 * (n + h) ≤ N) (hj : 1 ≤ j) (hjd : j ≤ d) {v : Role × Fin N → ℂ}
    (hv : v ∈ rowSpace ℂ (enlargedTriple d n h U)
      (graphTangentSpace (enlargedTriple d n h U)) N l j) :
    ∃ w ∈ rowSpace ℂ U (graphTangentSpace U) N l j,
      (∀ r i, value r (i + rectangleHeight h h r) v = value r i w) ∧
      (∀ r (i : Fin N), i < rectangleHeight h h r →
        ¬ j ≤ ((enlargedTriple d n h U).diagram r).rowLen i -
          ((enlargedTriple d n h U).diagram r).rowLen (i + l) →
            v (r, i) = value .output 0 v) ∧
      (¬ j ≤ d - U.output.rowLen l → value .output 0 w = value .output 0 v) := by
  have hn' (r : Role) := (Nat.le_add_right _ l).trans (hn r).le
  have hC (r : Role) : ((complementTriple d n n U).diagram r).colLen 0 ≤
      rectangleHeight (n + h) (n + h) r := (colLen_complementTriple_le U r 0).trans
    ((Nat.le_add_right _ _).trans_eq (rectangleHeight_add r).symm)
  have hC' (r : Role) := rowLen_complementTriple_le (d := d) (a := n) (b := n) U r 0
  have hOne' := (coefficient_complementTriple hn' hd).trans hOne
  obtain ⟨w', hw', hu', h₁⟩ := hComplement (a := n + h) (b := n + h)
    ((coefficient_complementTriple hC hC').trans hOne')
    (fun r ↦ rowLen_complementTriple_le _ r 0) (fun r ↦ colLen_complementTriple_le _ r 0)
    (by omega) (by omega) (by omega) hj hjd v hv (value .output 0 v)
    fun _ i hi ↦ by rw [← value_coe (.output, i) v, hi]
  rw [complementTriple_complementTriple hC hC'] at hw' hu'
  obtain ⟨w, hw, hu, h₂⟩ := hComplement hOne' hC'
    (fun r ↦ colLen_complementTriple_le U r 0) hl hl (by omega) hj hjd w' hw' _ hu'
  rw [complementTriple_complementTriple hn' hd] at hw hu
  have h₃ := reflect_twice hd hn hj hN hw hw' hv
    (fun r i i' h ↦ (add_comm _ _).trans (h₂ r i' i (by omega)))
    (fun r i i' h ↦ (add_comm _ _).trans (h₁ r i' i (by omega)))
  refine ⟨w, hw, h₃.1, h₃.2, fun hP ↦ ?_⟩
  rw [value_of_lt (show 0 < N by omega)]
  exact hu (lt_of_not_ge hP) _ rfl

/-- The row spaces of a triple and of the triple with added rows. -/
private theorem isExtension_enlargedTriple (hOne : LR.coefficient U.left U.right U.output = 1)
    (hd : U.output.rowLen 0 ≤ d) (hn : U.output.colLen 0 + 2 * l + 4 < n) (hh : 2 * l + 4 < h)
    (hN : 2 * (n + h) ≤ N) (hj : 1 ≤ j) (hjd : j ≤ d) {N' : ℕ} (hN' : U.output.colLen 0 ≤ N') :
    IsExtension (rectangleHeight h h)
      (fun p : Role × Fin N ↦ j ≤ ((enlargedTriple d n h U).diagram p.1).rowLen p.2 -
        ((enlargedTriple d n h U).diagram p.1).rowLen (p.2 + l)) (j ≤ d - U.output.rowLen l)
      (rowSpace ℂ U (graphTangentSpace U) N' l j)
      (rowSpace ℂ (enlargedTriple d n h U) (graphTangentSpace (enlargedTriple d n h U)) N l j) := by
  have hle (r : Role) : U.diagram r ≤ U.output := by
    have h (D E : YoungDiagram) (h : LR.coefficient D E U.output = 1) : D ≤ U.output :=
      not_not.mp fun hD ↦ by simp [LR.coefficient_eq_zero_of_not_le hD] at h
    cases r
    · exact h _ _ hOne
    · exact h _ _ ((LR.coefficient_comm _ _ _).trans hOne)
    · exact le_rfl
  have hc (r : Role) := YoungDiagram.colLen_le_of_le (hle r) 0
  have hd (r : Role) := (YoungDiagram.rowLen_le_of_le (hle r) 0).trans hd
  have ht (r : Role) := le_rectangleHeight (h := h) r
  have hn' (r : Role) : (U.diagram r).colLen 0 + l < rectangleHeight n n r := by
    have := hc r
    have := le_rectangleHeight (h := n) r
    omega
  have hl : l < n := by omega
  have hr (r : Role) (i : ℕ) := rowLen_enlargedTriple_add (h := h) hd
    (fun r ↦ (Nat.le_add_right _ l).trans (hn' r).le) r i
  constructor
  · intro w hw r i hi
    have := hc r
    have := ht r
    refine value_eq_zero hw ?_
    rw [rowLen_eq_zero (by omega)]
    exact hj
  · intro v hv r i hi
    have := hc r
    refine value_eq_zero hv ?_
    rw [← Nat.sub_add_cancel ((Nat.le_add_left _ N').trans hi), hr, rowLen_eq_zero (by omega)]
    exact hj
  · intro v hv v' h
    exact rowSpace_congr hv h
  · intro r i hA hi
    by_contra h₀
    have := ht r
    simp only at hA
    rw [rowLen_enlargedTriple_of_lt r hi, rowLen_enlargedTriple_of_lt r (by omega)] at hA
    omega
  · intro w hw
    obtain ⟨w₁, hw₁, h₁⟩ := exists_resize (N' := N) (fun r ↦ (hc r).trans hN')
      (fun r ↦ (hc r).trans (by omega)) hj hw
    obtain ⟨v, hv, h₂, h₃⟩ := exists_extend hComplement hOne hd hn' hl hN hj hjd hw₁
      (value .output 0 w) fun _ ↦ h₁ _ _
    refine rowSpace_congr hv fun p hp ↦ ?_
    change (if p.2 < rectangleHeight h h p.1 then value .output 0 else _) w = _
    split_ifs with hi
    · exact (h₃ _ _ hi hp).symm
    · rw [← h₁, ← h₂, Nat.sub_add_cancel (not_lt.mp hi), value_coe]
  · intro v hv
    obtain ⟨w, hw, h₁, -⟩ := exists_restrict hComplement hOne hd hn' hl hN hj hjd hv
    obtain ⟨w', hw', h₂⟩ := exists_resize (N' := N') (fun r ↦ (hc r).trans (by omega))
      (fun r ↦ (hc r).trans hN') hj hw
    convert hw' using 1
    exact funext fun p ↦ (h₁ _ _).trans ((h₂ _ _).symm.trans (value_coe p w'))
  · intro v hv r i hi hA
    obtain ⟨w, hw, -, h₁, -⟩ := exists_restrict hComplement hOne hd hn' hl hN hj hjd hv
    exact h₁ r i hi hA
  · intro hP
    obtain ⟨v, hv, h₂, h₃⟩ := exists_extend hComplement hOne hd hn' hl hN hj hjd
      (zero_mem (rowSpace ℂ U (graphTangentSpace U) N l j)) 1 fun h ↦ absurd hP h
    refine rowSpace_congr hv fun p hp ↦ ?_
    change (if p.2 < rectangleHeight h h p.1 then 1 else 0) = _
    split_ifs with hi
    · exact (h₃ _ _ hi hp).symm
    · rw [← value_coe p v, ← Nat.sub_add_cancel (not_lt.mp hi), h₂, map_zero]
  · intro v hv hP
    obtain ⟨w, hw, h₁, -, h₂⟩ := exists_restrict hComplement hOne hd hn' hl hN hj hjd hv
    rw [← h₂ hP, ← h₁, Nat.zero_add]

/-- If the restriction of the form to the row spaces of the triples with added rows has at most
the rank given by the dimension of their intersection, then the same holds for the original
triples. The first hypothesis describes the row spaces of a complementary triple. -/
theorem finrank_rowForm_le_of_enlarged
    {U V : DiagramTriple} (hU : LR.coefficient U.left U.right U.output = 1)
    (hV : LR.coefficient V.left V.right V.output = 1) {d e n h l j k N : ℕ}
    (hd : U.output.rowLen 0 ≤ d) (he : V.output.rowLen 0 ≤ e)
    (hnU : U.output.colLen 0 + 2 * l + 4 < n) (hnV : V.output.colLen 0 + 2 * l + 4 < n)
    (hh : 2 * l + 4 < h) (hN : 2 * (n + h) ≤ N) (hj : 1 ≤ j) (hjd : j ≤ d) (hk : 1 ≤ k)
    (hke : k ≤ e)
    (hRank :
      let X := rowSpace ℂ (enlargedTriple d n h U)
        (graphTangentSpace (enlargedTriple d n h U)) N l j
      let Y := rowSpace ℂ (enlargedTriple e n h V)
        (graphTangentSpace (enlargedTriple e n h V)) N l k
      finrank ℂ (LinearMap.range ((rowForm (rowPosition (N := N)) ℂ).domRestrict₁₂ X Y)) ≤
        finrank ℂ (X ⊓ Y : Submodule ℂ (Role × Fin N → ℂ)))
    {N' : ℕ} (hNU : U.output.colLen 0 ≤ N') (hNV : V.output.colLen 0 ≤ N') :
    let X := rowSpace ℂ U (graphTangentSpace U) N' l j
    let Y := rowSpace ℂ V (graphTangentSpace V) N' l k
    finrank ℂ (LinearMap.range ((rowForm (rowPosition (N := N')) ℂ).domRestrict₁₂ X Y)) ≤
      finrank ℂ (X ⊓ Y : Submodule ℂ (Role × Fin N' → ℂ)) := by
  have ht (r : Role) := le_rectangleHeight (h := h) r
  exact (isExtension_enlargedTriple hComplement hU hd hnU hh hN hj hjd hNU).finrank_le
    (fun r ↦ (Nat.zero_lt_of_lt hh).trans_le (ht r).1) (fun r ↦ (ht r).2.trans_lt (by omega))
    (isExtension_enlargedTriple hComplement hV he hnV hh hN hk hke hNV) hRank

end Enlarged

end QtSelection.ContentRule
