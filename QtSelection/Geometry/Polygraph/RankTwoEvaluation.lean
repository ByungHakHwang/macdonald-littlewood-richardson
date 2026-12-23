import QtSelection.Geometry.Polygraph.RankTwoGrading

/-!
# Diagonal evaluation of Haiman's rank-two polynomials

On the section indexed by its own assignment, the polynomial is a sign
times independent powers of the two horizontal coordinates and the
vertical difference. This gives a direct nonvanishing witness.
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph.RankTwo

universe u

variable (R : Type u) [CommRing R] {l : ℕ}

local notation "X₁" => (X (0, false) : OrderedRing R (Fin 2))
local notation "X₂" => (X (1, false) : OrderedRing R (Fin 2))
local notation "Y₁" => (X (0, true) : OrderedRing R (Fin 2))
local notation "Y₂" => (X (1, true) : OrderedRing R (Fin 2))
local notation "Δ" => Y₁ - Y₂

/-- The exponent of the sign in the constant polynomial's own section evaluation. -/
def constantSignExponent (f : Fin l → Fin 2) : ℕ :=
  if hl : 0 < l then
    let i₀ : Fin l := ⟨0, hl⟩
    if f i₀ = 0 then (differentAssigned f i₀).card else 0
  else 0

/-- The exponent of the sign in the second-axis polynomial's own section evaluation. -/
def secondAxisSignExponent (f : Fin l → Fin 2) (h : ℕ) : ℕ :=
  if h = 0 then constantSignExponent f else (smallestAssigned f h).card

/-- The exponent of the sign for a general exponent pair. -/
def basisSignExponent (f : Fin l → Fin 2) (e₁ e₂ : ℕ) : ℕ :=
  let h := min e₁ e₂
  if e₁ - h = 0 then secondAxisSignExponent f (e₂ - h) else
    secondAxisSignExponent (exchangeAssignment f) (e₁ - h - 1) +
      secondAxisVerticalDegree (exchangeAssignment f) (e₁ - h - 1)

private theorem neg_pow_eq_sign {A : Type*} [CommRing A] (v : A) (h : ℕ) :
    (-v) ^ h = (-1) ^ h * v ^ h := by rw [← mul_pow, neg_one_mul]

/-- Haiman's equation (90) evaluated on its own assignment. -/
theorem sectionEval_constantPolynomial_self (f : Fin l → Fin 2) :
    sectionEval R (Fin 2) (Fin l) f (constantPolynomial R f) =
      (-1) ^ constantSignExponent f * Δ ^ constantVerticalDegree f := by
  by_cases hl : 0 < l
  · let i₀ : Fin l := ⟨0, hl⟩
    let D := differentAssigned f i₀
    rw [sectionEval_constantPolynomial_pos R f f hl]
    change (∏ j ∈ D, (X (f j, true) - X (f i₀, true))) *
      (if f i₀ = 0 then X (f i₀, true) - Y₂ else 1) = _
    by_cases h₀ : f i₀ = 0
    · have hProd : (∏ j ∈ D, (X (f j, true) - X (f i₀, true))) = (-Δ) ^ D.card := by
        rw [← Finset.prod_const]
        apply Finset.prod_congr rfl
        intro j hj
        have hj' : f j ≠ 0 := by
          change j ∈ differentAssigned f i₀ at hj
          exact h₀ ▸ ((Finset.mem_filter.mp hj).2.2)
        rw [h₀, Fin.eq_one_of_ne_zero _ hj', neg_sub]
      rw [hProd, neg_pow_eq_sign, h₀]
      simp [constantSignExponent, constantVerticalDegree, hl, i₀, D, h₀, pow_succ, mul_assoc]
    · have h₁ := Fin.eq_one_of_ne_zero _ h₀
      have hProd : (∏ j ∈ D, (X (f j, true) - X (f i₀, true))) = Δ ^ D.card := by
        rw [← Finset.prod_const]
        apply Finset.prod_congr rfl
        intro j hj
        have hj' : f j ≠ 1 := by
          change j ∈ differentAssigned f i₀ at hj
          exact h₁ ▸ ((Finset.mem_filter.mp hj).2.2)
        rw [h₁, (fin_two_cases _).resolve_right hj']
      simp [hProd, constantSignExponent, constantVerticalDegree, hl, i₀, D, h₀]
  · simp [constantPolynomial, constantSignExponent, constantVerticalDegree, hl]

/-- The right boundary polynomial evaluated on its own assignment. -/
theorem sectionEval_secondAxisPolynomial_self (f : Fin l → Fin 2) (h : ℕ) :
    sectionEval R (Fin 2) (Fin l) f (secondAxisPolynomial R f h) =
      (-1) ^ secondAxisSignExponent f h * X₂ ^ h * Δ ^ secondAxisVerticalDegree f h := by
  by_cases h₀ : h = 0
  · subst h
    simp [secondAxisPolynomial, secondAxisSignExponent, secondAxisVerticalDegree,
      sectionEval_constantPolynomial_self]
  · rw [sectionEval_secondAxisPolynomial_pos R f f (Nat.pos_of_ne_zero h₀)]
    let S := smallestAssigned f h
    let T := remainingAssigned f h
    have hS : (∏ i ∈ S, (X (f i, false) - X₁ - X₂)) = (-X₂) ^ S.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro i hi
      rw [(mem_firstAssigned _ _).mp (smallestAssigned_subset f h hi), sub_self, zero_sub]
    have hT : (∏ i ∈ T, (X (f i, true) - Y₂)) = Δ ^ T.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro i hi
      change i ∈ firstAssigned f \ smallestAssigned f h at hi
      rw [(mem_firstAssigned _ _).mp (Finset.mem_sdiff.mp hi).1]
    change X₂ ^ (h - S.card) * (∏ i ∈ S, _) * (∏ i ∈ T, _) = _
    rw [hS, hT, neg_pow_eq_sign]
    have hCard : S.card ≤ h := by
      change (smallestAssigned f h).card ≤ h
      rw [card_smallestAssigned]
      exact Nat.min_le_left _ _
    calc
      _ = (-1) ^ S.card * (X₂ ^ (h - S.card) * X₂ ^ S.card) * Δ ^ T.card := by ac_rfl
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hCard]; simp [secondAxisSignExponent,
        secondAxisVerticalDegree, h₀, S, T]

private theorem exchangeOrdered_X (s : Fin 2) (t : Bool) :
    exchangeOrderedCoordinates R (X (s, t)) = X (exchangeLabel s, t) := by
  simp [exchangeOrderedCoordinates]

/-- The diagonal section restriction is a signed monomial in `x₁`, `x₂`, and `y₁ - y₂`. -/
theorem sectionEval_basisPolynomial_self (f : Fin l → Fin 2) (e₁ e₂ : ℕ) :
    sectionEval R (Fin 2) (Fin l) f (basisPolynomial R f e₁ e₂) =
      (-1) ^ basisSignExponent f e₁ e₂ * X₁ ^ e₁ * X₂ ^ e₂ * Δ ^ basisVerticalDegree f e₁ e₂ := by
  induction e₁ generalizing e₂ with
  | zero =>
    simp [basisSignExponent, basisVerticalDegree, sectionEval_secondAxisPolynomial_self]
  | succ e₁ ih =>
    cases e₂ with
    | zero =>
      rw [basisPolynomial_zero_right R f (Nat.succ_pos e₁), map_mul,
        sectionEval_exchangeCoordinates, basisPolynomial_zero_left]
      simp only [sectionEval_original, Nat.succ_sub_one, sectionEval_secondAxisPolynomial_self,
        map_mul, map_pow, map_neg, map_one, map_sub, exchangeOrdered_X, exchangeLabel_zero, exchangeLabel_one]
      have hDiff : Y₂ - Y₁ = -Δ := (neg_sub _ _).symm
      rw [hDiff, neg_pow_eq_sign Δ]
      simp [basisSignExponent, basisVerticalDegree, pow_add, pow_succ]
      ring
    | succ e₂ =>
      rw [basisPolynomial_succ_succ, map_mul, map_mul, ih e₂]
      simp only [sectionEval_original, basisSignExponent, basisVerticalDegree, Nat.succ_min_succ,
        Nat.succ_sub_succ_eq_sub, pow_succ]
      ac_rfl

variable [IsDomain R]

/-- No canonical polynomial vanishes on its indexing section over a domain. -/
theorem sectionEval_basisPolynomial_self_ne_zero (f : Fin l → Fin 2) (e₁ e₂ : ℕ) :
    sectionEval R (Fin 2) (Fin l) f (basisPolynomial R f e₁ e₂) ≠ 0 := by
  have hDiff : Δ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have he := congrArg Prod.fst (MvPolynomial.X_injective (R := R) h)
    exact Fin.zero_ne_one he
  rw [sectionEval_basisPolynomial_self]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ (X_ne_zero _))) (pow_ne_zero _ (X_ne_zero _))) (pow_ne_zero _ hDiff)

end QtSelection.Geometry.Polygraph.RankTwo
