import QtSelection.Geometry.Polygraph.CoordinateRing

/-!
# Haiman's polynomials for two original points

The four definitions follow Haiman's equations (90)–(93) in §4.6 of *Hilbert schemes,
polygraphs, and the Macdonald positivity conjecture*. Label `0` in `Fin 2`
is the first original point. An empty additional list has constant
degree-zero polynomial `1`.
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph.RankTwo

universe u v

variable (R : Type u) [CommRing R] (κ : Type v)

/-- The horizontal coordinate of an original point. -/
abbrev x (s : Fin 2) : AmbientRing R (Fin 2) κ := X (.inl (s, false))

/-- The vertical coordinate of an original point. -/
abbrev y (s : Fin 2) : AmbientRing R (Fin 2) κ := X (.inl (s, true))

variable {κ}

/-- The horizontal coordinate of an additional point. -/
abbrev a (i : κ) : AmbientRing R (Fin 2) κ := X (.inr (i, false))

/-- The vertical coordinate of an additional point. -/
abbrev b (i : κ) : AmbientRing R (Fin 2) κ := X (.inr (i, true))

/-- Exchange the two original labels. -/
def exchangeLabel : Equiv.Perm (Fin 2) := Equiv.swap 0 1

@[simp] theorem exchangeLabel_zero : exchangeLabel 0 = 1 := Equiv.swap_apply_left _ _

@[simp] theorem exchangeLabel_one : exchangeLabel 1 = 0 := Equiv.swap_apply_right _ _

@[simp] theorem exchangeLabel_apply_apply (s : Fin 2) : exchangeLabel (exchangeLabel s) = s := by
  fin_cases s <;> simp

/-- Exchange the two possible values of every additional label. -/
def exchangeAssignment (f : κ → Fin 2) : κ → Fin 2 := exchangeLabel ∘ f

/-- Exchange the two original points, preserving additional coordinates and axes. -/
def exchangeVariables : ((Fin 2 × Bool) ⊕ (κ × Bool)) ≃ ((Fin 2 × Bool) ⊕ (κ × Bool)) :=
  Equiv.sumCongr (exchangeLabel.prodCongr (Equiv.refl Bool)) (Equiv.refl (κ × Bool))

/-- The polynomial automorphism used in Haiman's equation (92). -/
def exchangeCoordinates : AmbientRing R (Fin 2) κ ≃ₐ[R] AmbientRing R (Fin 2) κ :=
  renameEquiv R exchangeVariables

@[simp] theorem exchangeCoordinates_x (s : Fin 2) :
    exchangeCoordinates R (x R κ s) = x R κ (exchangeLabel s) := by
  simp [exchangeCoordinates, exchangeVariables]

@[simp] theorem exchangeCoordinates_y (s : Fin 2) :
    exchangeCoordinates R (y R κ s) = y R κ (exchangeLabel s) := by
  simp [exchangeCoordinates, exchangeVariables]

@[simp] theorem exchangeCoordinates_a (i : κ) : exchangeCoordinates R (a R i) = a R i := by
  simp [exchangeCoordinates, exchangeVariables]

@[simp] theorem exchangeCoordinates_b (i : κ) : exchangeCoordinates R (b R i) = b R i := by
  simp [exchangeCoordinates, exchangeVariables]

/-- Exchange the original labels in a section's polynomial ring. -/
def exchangeOrderedCoordinates : OrderedRing R (Fin 2) ≃ₐ[R] OrderedRing R (Fin 2) :=
  renameEquiv R (exchangeLabel.prodCongr (Equiv.refl Bool))

/-- Exchanging coordinates on the ambient ring exchanges the restricting section. -/
theorem sectionEval_exchangeCoordinates (g : κ → Fin 2) (p : AmbientRing R (Fin 2) κ) :
    sectionEval R (Fin 2) κ g (exchangeCoordinates R p) =
      exchangeOrderedCoordinates R (sectionEval R (Fin 2) κ (exchangeAssignment g) p) := by
  suffices h : (sectionEval R (Fin 2) κ g).comp (exchangeCoordinates R).toAlgHom =
      (exchangeOrderedCoordinates R).toAlgHom.comp (sectionEval R (Fin 2) κ (exchangeAssignment g)) from
    DFunLike.congr_fun h p
  apply MvPolynomial.algHom_ext
  rintro (⟨s, t⟩ | ⟨i, t⟩)
  · simp [exchangeCoordinates, exchangeVariables, exchangeOrderedCoordinates]
  · simp [exchangeCoordinates, exchangeVariables, exchangeOrderedCoordinates, exchangeAssignment]

variable {l : ℕ}

/-- The indices assigned to the first original point. -/
def firstAssigned (f : Fin l → Fin 2) : Finset (Fin l) := Finset.univ.filter fun i ↦ f i = 0

@[simp] theorem mem_firstAssigned (f : Fin l → Fin 2) (i : Fin l) :
    i ∈ firstAssigned f ↔ f i = 0 := by simp [firstAssigned]

/-- The smallest `h` indices assigned to the first original point. -/
def smallestAssigned (f : Fin l → Fin 2) (h : ℕ) : Finset (Fin l) :=
  ((firstAssigned f).sort.take h).toFinset

theorem smallestAssigned_subset (f : Fin l → Fin 2) (h : ℕ) :
    smallestAssigned f h ⊆ firstAssigned f := by
  intro i hi
  simp only [smallestAssigned, List.mem_toFinset] at hi
  exact (Finset.mem_sort (s := firstAssigned f) (· ≤ ·)).mp (List.mem_of_mem_take hi)

theorem card_smallestAssigned (f : Fin l → Fin 2) (h : ℕ) :
    (smallestAssigned f h).card = min h (firstAssigned f).card := by
  rw [smallestAssigned, List.toFinset_card_of_nodup ((firstAssigned f).sort_nodup _).take,
    List.length_take, Finset.length_sort]

/-- The other indices assigned to the first original point. -/
def remainingAssigned (f : Fin l → Fin 2) (h : ℕ) : Finset (Fin l) :=
  firstAssigned f \ smallestAssigned f h

/-- The indices with value different from that at the first additional point. -/
def differentAssigned (f : Fin l → Fin 2) (i₀ : Fin l) : Finset (Fin l) :=
  Finset.univ.filter fun j ↦ j ≠ i₀ ∧ f j ≠ f i₀

/-- Haiman's degree-zero polynomial in Haiman's equation (90). -/
def constantPolynomial (f : Fin l → Fin 2) : AmbientRing R (Fin 2) (Fin l) :=
  if h : 0 < l then
    let i₀ : Fin l := ⟨0, h⟩
    (∏ j ∈ differentAssigned f i₀, (b R j - b R i₀)) *
      if f i₀ = 0 then b R i₀ - y R (Fin l) 1 else 1
  else 1

@[simp] theorem constantPolynomial_empty (f : Fin 0 → Fin 2) : constantPolynomial R f = 1 := by
  simp [constantPolynomial]

/-- The boundary polynomial on the second axis, from (90) and (91). -/
def secondAxisPolynomial (f : Fin l → Fin 2) (h : ℕ) : AmbientRing R (Fin 2) (Fin l) :=
  if h = 0 then constantPolynomial R f else
    x R (Fin l) 1 ^ (h - (smallestAssigned f h).card) *
      (∏ i ∈ smallestAssigned f h, (a R i - x R (Fin l) 0 - x R (Fin l) 1)) *
      ∏ j ∈ remainingAssigned f h, (b R j - y R (Fin l) 1)

/-- The boundary reduction uses (92) when the first degree is positive. -/
private def boundaryPolynomial (f : Fin l → Fin 2) (e₁ e₂ : ℕ) : AmbientRing R (Fin 2) (Fin l) :=
  if e₁ = 0 then secondAxisPolynomial R f e₂ else
    x R (Fin l) 0 * exchangeCoordinates R (secondAxisPolynomial R (exchangeAssignment f) (e₁ - 1))

/-- The exact polynomial indexed by an exponent pair and an assignment in Haiman §4.6. -/
def basisPolynomial (f : Fin l → Fin 2) (e₁ e₂ : ℕ) : AmbientRing R (Fin 2) (Fin l) :=
  let h := min e₁ e₂
  (x R (Fin l) 0 * x R (Fin l) 1) ^ h * boundaryPolynomial R f (e₁ - h) (e₂ - h)

@[simp] theorem basisPolynomial_zero_left (f : Fin l → Fin 2) (h : ℕ) :
    basisPolynomial R f 0 h = secondAxisPolynomial R f h := by
  simp [basisPolynomial, boundaryPolynomial]

@[simp] theorem basisPolynomial_zero_zero (f : Fin l → Fin 2) :
    basisPolynomial R f 0 0 = constantPolynomial R f := by
  simp [secondAxisPolynomial]

theorem basisPolynomial_zero_right (f : Fin l → Fin 2) {h : ℕ} (hh : 0 < h) :
    basisPolynomial R f h 0 =
      x R (Fin l) 0 * exchangeCoordinates R (basisPolynomial R (exchangeAssignment f) 0 (h - 1)) := by
  simp [basisPolynomial, boundaryPolynomial, hh.ne']

/-- Multiplication by `x₁x₂` increases both indices by one. -/
theorem basisPolynomial_succ_succ (f : Fin l → Fin 2) (e₁ e₂ : ℕ) :
    basisPolynomial R f (e₁ + 1) (e₂ + 1) =
      (x R (Fin l) 0 * x R (Fin l) 1) * basisPolynomial R f e₁ e₂ := by
  simp only [basisPolynomial, Nat.succ_min_succ, Nat.succ_sub_succ_eq_sub, pow_succ', mul_assoc]

/-- The image of Haiman's polynomial in the actual polygraph coordinate ring. -/
def basisElement (f : Fin l → Fin 2) (e₁ e₂ : ℕ) : CoordinateRing R (Fin 2) (Fin l) :=
  Ideal.Quotient.mk _ (basisPolynomial R f e₁ e₂)

@[simp] theorem restrict_basisElement (f g : Fin l → Fin 2) (e₁ e₂ : ℕ) :
    restrict R (Fin 2) (Fin l) g (basisElement R f e₁ e₂) =
      sectionEval R (Fin 2) (Fin l) g (basisPolynomial R f e₁ e₂) := rfl

/-- Section evaluation of the positive second-axis polynomial. -/
theorem sectionEval_secondAxisPolynomial_pos (f g : Fin l → Fin 2) {h : ℕ} (hh : 0 < h) :
    sectionEval R (Fin 2) (Fin l) g (secondAxisPolynomial R f h) =
      X (1, false) ^ (h - (smallestAssigned f h).card) *
        (∏ i ∈ smallestAssigned f h, (X (g i, false) - X (0, false) - X (1, false))) *
        ∏ j ∈ remainingAssigned f h, (X (g j, true) - X (1, true)) := by
  simp [secondAxisPolynomial, hh.ne']

/-- Section evaluation of the degree-zero polynomial when the list is nonempty. -/
theorem sectionEval_constantPolynomial_pos (f g : Fin l → Fin 2) (hl : 0 < l) :
    let i₀ : Fin l := ⟨0, hl⟩
    sectionEval R (Fin 2) (Fin l) g (constantPolynomial R f) =
      (∏ j ∈ differentAssigned f i₀, (X (g j, true) - X (g i₀, true))) *
        if f i₀ = 0 then X (g i₀, true) - X (1, true) else 1 := by
  dsimp only
  rw [constantPolynomial, dite_eq_left hl]
  split <;> simp_all

end QtSelection.Geometry.Polygraph.RankTwo
