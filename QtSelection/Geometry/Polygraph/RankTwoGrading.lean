import QtSelection.Geometry.Polygraph.RankTwoPolynomials

/-!
# Bidegrees of the rank-two polygraph polynomials
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph.RankTwo

universe u

variable (R : Type u) [CommRing R] {l : ℕ}

/-- The horizontal and vertical degree of each variable. -/
def bidegreeWeight {κ : Type*} : ((Fin 2 × Bool) ⊕ (κ × Bool)) → ℕ × ℕ
  | .inl (_, false) | .inr (_, false) => (1, 0)
  | .inl (_, true) | .inr (_, true) => (0, 1)

private theorem x_bihomogeneous (s : Fin 2) :
    (x R (Fin l) s).IsWeightedHomogeneous bidegreeWeight (1, 0) :=
  isWeightedHomogeneous_X R bidegreeWeight _

private theorem y_bihomogeneous (s : Fin 2) :
    (y R (Fin l) s).IsWeightedHomogeneous bidegreeWeight (0, 1) :=
  isWeightedHomogeneous_X R bidegreeWeight _

private theorem a_bihomogeneous (i : Fin l) :
    (a R i).IsWeightedHomogeneous bidegreeWeight (1, 0) :=
  isWeightedHomogeneous_X R bidegreeWeight _

private theorem b_bihomogeneous (i : Fin l) :
    (b R i).IsWeightedHomogeneous bidegreeWeight (0, 1) :=
  isWeightedHomogeneous_X R bidegreeWeight _

private theorem exchange_preserves_bidegree {p : AmbientRing R (Fin 2) (Fin l)} {d : ℕ × ℕ}
    (hp : p.IsWeightedHomogeneous bidegreeWeight d) :
    (exchangeCoordinates R p).IsWeightedHomogeneous bidegreeWeight d := by
  classical
  intro c hc
  have hm := mem_support_iff.mpr hc
  change c ∈ (rename exchangeVariables p).support at hm
  rw [support_rename_of_injective exchangeVariables.injective] at hm
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hm
  have hVars : (bidegreeWeight : ((Fin 2 × Bool) ⊕ (Fin l × Bool)) → ℕ × ℕ) ∘ exchangeVariables =
      bidegreeWeight := by
    funext s
    rcases s with ⟨i, u⟩ | ⟨i, u⟩ <;> cases u <;> rfl
  have hWeight : Finsupp.weight bidegreeWeight (Finsupp.mapDomain (exchangeVariables (κ := Fin l)) e) =
      Finsupp.weight (bidegreeWeight ∘ exchangeVariables) e := by
    unfold Finsupp.weight
    simp
  rw [hWeight, hVars]
  exact hp (mem_support_iff.mp he)

/-- The vertical degree in Haiman's equation (90). -/
def constantVerticalDegree (f : Fin l → Fin 2) : ℕ :=
  if hl : 0 < l then
    let i₀ : Fin l := ⟨0, hl⟩
    (differentAssigned f i₀).card + if f i₀ = 0 then 1 else 0
  else 0

/-- The vertical degree in the second-axis boundary formulas (90) and (91). -/
def secondAxisVerticalDegree (f : Fin l → Fin 2) (h : ℕ) : ℕ :=
  if h = 0 then constantVerticalDegree f else (remainingAssigned f h).card

/-- The vertical degree of the polynomial with a given exponent pair. -/
def basisVerticalDegree (f : Fin l → Fin 2) (e₁ e₂ : ℕ) : ℕ :=
  let h := min e₁ e₂
  if e₁ - h = 0 then secondAxisVerticalDegree f (e₂ - h) else
    secondAxisVerticalDegree (exchangeAssignment f) (e₁ - h - 1)

private theorem product_bihomogeneous (s : Finset (Fin l)) (p : Fin l → AmbientRing R (Fin 2) (Fin l))
    (d₁ d₂ : ℕ) (hp : ∀ i ∈ s, (p i).IsWeightedHomogeneous bidegreeWeight (d₁, d₂)) :
    (∏ i ∈ s, p i).IsWeightedHomogeneous bidegreeWeight (s.card * d₁, s.card * d₂) := by
  simpa [Finset.sum_const, Prod.smul_mk, nsmul_eq_mul] using
    IsWeightedHomogeneous.prod s p (fun _ ↦ (d₁, d₂)) hp

/-- The polynomial of Haiman's equation (90) is bihomogeneous with horizontal degree zero. -/
theorem constantPolynomial_bidegree (f : Fin l → Fin 2) :
    (constantPolynomial R f).IsWeightedHomogeneous bidegreeWeight (0, constantVerticalDegree f) := by
  by_cases hl : 0 < l
  · let i₀ : Fin l := ⟨0, hl⟩
    have hD : (∏ j ∈ differentAssigned f i₀, (b R j - b R i₀)).IsWeightedHomogeneous
        bidegreeWeight (0, (differentAssigned f i₀).card) := by
      simpa using product_bihomogeneous R (differentAssigned f i₀) (fun j ↦ b R j - b R i₀) 0 1
        (fun j _ ↦ (b_bihomogeneous R j).sub (b_bihomogeneous R i₀))
    by_cases h : f i₀ = 0
    · have hb := (b_bihomogeneous R i₀).sub (y_bihomogeneous R (l := l) 1)
      simpa [constantPolynomial, constantVerticalDegree, hl, h, i₀] using hD.mul hb
    · simpa [constantPolynomial, constantVerticalDegree, hl, h, i₀] using hD
  · have hOne : (1 : AmbientRing R (Fin 2) (Fin l)).IsWeightedHomogeneous bidegreeWeight (0, 0) :=
      isWeightedHomogeneous_one R bidegreeWeight
    simpa [constantPolynomial, constantVerticalDegree, hl] using hOne

/-- The boundary polynomial has horizontal degree `h`. -/
theorem secondAxisPolynomial_bidegree (f : Fin l → Fin 2) (h : ℕ) :
    (secondAxisPolynomial R f h).IsWeightedHomogeneous bidegreeWeight (h, secondAxisVerticalDegree f h) := by
  by_cases hz : h = 0
  · subst h
    simpa [secondAxisPolynomial, secondAxisVerticalDegree] using constantPolynomial_bidegree R f
  · let S := smallestAssigned f h
    let T := remainingAssigned f h
    have hS : (∏ i ∈ S, (a R i - x R (Fin l) 0 - x R (Fin l) 1)).IsWeightedHomogeneous
        bidegreeWeight (S.card, 0) := by
      simpa using product_bihomogeneous R S (fun i ↦ a R i - x R (Fin l) 0 - x R (Fin l) 1) 1 0
        (fun i _ ↦ ((a_bihomogeneous R i).sub (x_bihomogeneous R 0)).sub (x_bihomogeneous R 1))
    have hT : (∏ j ∈ T, (b R j - y R (Fin l) 1)).IsWeightedHomogeneous bidegreeWeight (0, T.card) := by
      simpa using product_bihomogeneous R T (fun j ↦ b R j - y R (Fin l) 1) 0 1
        (fun j _ ↦ (b_bihomogeneous R j).sub (y_bihomogeneous R 1))
    have hx : (x R (Fin l) 1 ^ (h - S.card)).IsWeightedHomogeneous bidegreeWeight (h - S.card, 0) := by
      simpa [Prod.smul_mk, nsmul_eq_mul] using (x_bihomogeneous R (l := l) 1).pow (h - S.card)
    have hxS : h - S.card + S.card = h := by
      apply Nat.sub_add_cancel
      change (smallestAssigned f h).card ≤ h
      rw [card_smallestAssigned]
      exact Nat.min_le_left _ _
    simpa [secondAxisPolynomial, secondAxisVerticalDegree, hz, S, T, hxS] using (hx.mul hS).mul hT

/-- Haiman's polynomials are bihomogeneous with horizontal degree `e₁ + e₂`. -/
theorem basisPolynomial_bidegree (f : Fin l → Fin 2) (e₁ e₂ : ℕ) :
    (basisPolynomial R f e₁ e₂).IsWeightedHomogeneous bidegreeWeight (e₁ + e₂, basisVerticalDegree f e₁ e₂) := by
  induction e₁ generalizing e₂ with
  | zero =>
    simpa [basisVerticalDegree] using secondAxisPolynomial_bidegree R f e₂
  | succ e₁ ih =>
    cases e₂ with
    | zero =>
      rw [basisPolynomial_zero_right R f (Nat.succ_pos e₁), basisPolynomial_zero_left]
      have hp := exchange_preserves_bidegree R (secondAxisPolynomial_bidegree R (exchangeAssignment f) e₁)
      have hj := (x_bihomogeneous R (l := l) 0).mul hp
      simpa [basisVerticalDegree, Nat.succ_eq_add_one, Nat.add_comm 1 e₁] using hj
    | succ e₂ =>
      rw [basisPolynomial_succ_succ]
      have hp := ((x_bihomogeneous R (l := l) 0).mul (x_bihomogeneous R (l := l) 1)).mul (ih e₂)
      have hd : e₁ + 1 + (e₂ + 1) = 1 + 1 + (e₁ + e₂) := by omega
      simpa [basisVerticalDegree, Nat.succ_min_succ, Nat.succ_sub_succ_eq_sub, Nat.succ_eq_add_one, hd] using hp

end QtSelection.Geometry.Polygraph.RankTwo
