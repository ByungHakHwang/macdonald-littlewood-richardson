import QtSelection.Geometry.Polygraph.CoordinateAxes
import QtSelection.Geometry.Polygraph.RankTwoEvaluation
import QtSelection.Geometry.Polygraph.RankTwoExchange

/-!
# Section tests for linear independence of Haiman's rank-two polynomials
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph.RankTwo

universe u v

private theorem coeff_eq_zero_of_triangular_sum {A : Type u} [CommRing A] [IsDomain A]
    {ι : Type v} [Fintype ι] (r : ι → ℕ) (w : ι → ι → A)
    (hdiag : ∀ i, w i i ≠ 0)
    (hupper : ∀ i j, r j ≤ r i → i ≠ j → w i j = 0)
    (c : ι → A) (hsum : ∀ j, ∑ i, c i * w i j = 0) : ∀ j, c j = 0 := by
  classical
  have hmain (d : ℕ) : ∀ j, r j = d → c j = 0 := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro j hj
      have he : ∑ i, c i * w i j = c j * w j j := by
        apply Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
        intro i _ hij
        by_cases hi : r i < d
        · rw [ih (r i) hi i rfl, zero_mul]
        · rw [hupper i j (by omega) hij, mul_zero]
      exact (mul_eq_zero.mp (he.symm.trans (hsum j))).resolve_right (hdiag j)
  exact fun j ↦ hmain (r j) j rfl

variable (R : Type u) [CommRing R] {l : ℕ}

local notation "V" => VerticalRing R (Fin 2)
local notation "A" => CoordinateRing R (Fin 2) (Fin l)
local notation "P" => Polynomial V
local notation "Z" => (Polynomial.X : P)
local notation "Δ" => ((X (0 : Fin 2) - X 1) : V)

/-- Set the first horizontal coordinate to zero and retain the second. -/
def secondOrderedAxis : OrderedRing R (Fin 2) →ₐ[R] P :=
  aeval fun p : Fin 2 × Bool ↦ if p.2 then Polynomial.C (X p.1) else
    if p.1 = 0 then 0 else Z

@[simp] theorem secondOrderedAxis_horizontal (i : Fin 2) :
    secondOrderedAxis R (X (i, false)) = if i = 0 then 0 else Z := by
  simp [secondOrderedAxis]

@[simp] theorem secondOrderedAxis_vertical (i : Fin 2) :
    secondOrderedAxis R (X (i, true)) = Polynomial.C (X i) := by
  simp [secondOrderedAxis]

private theorem secondOrderedAxis_rename_vertical (v : V) :
    secondOrderedAxis R (rename (fun i : Fin 2 ↦ (i, true)) v) = Polynomial.C v := by
  let f := (secondOrderedAxis R).toRingHom.comp
    (rename (R := R) (fun i : Fin 2 ↦ (i, true))).toRingHom
  have he : f = Polynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change secondOrderedAxis R (rename (fun i : Fin 2 ↦ (i, true)) (C r)) = Polynomial.C (C r)
      rw [rename_C]
      exact (secondOrderedAxis R).commutes r
    · intro i
      change secondOrderedAxis R (rename (fun i : Fin 2 ↦ (i, true)) (X i)) = _
      rw [rename_X, secondOrderedAxis_vertical]
  exact DFunLike.congr_fun he v

/-- Read the restriction of a polygraph element to the second horizontal axis of a section. -/
def secondSectionAxis (g : Fin l → Fin 2) : A →ₐ[V] P where
  __ := ((secondOrderedAxis R).comp (restrict R (Fin 2) (Fin l) g)).toRingHom
  commutes' c := by
    change secondOrderedAxis R (restrict R (Fin 2) (Fin l) g
      (originalCoordinates R (Fin 2) (Fin l) (rename (fun i : Fin 2 ↦ (i, true)) c))) = Polynomial.C c
    rw [show restrict R (Fin 2) (Fin l) g
      (originalCoordinates R (Fin 2) (Fin l) (rename (fun i : Fin 2 ↦ (i, true)) c)) = _ from
        DFunLike.congr_fun (restrict_originalCoordinates R (Fin 2) (Fin l) g) _]
    exact secondOrderedAxis_rename_vertical R c

@[simp] theorem secondSectionAxis_mk (g : Fin l → Fin 2) (p : AmbientRing R (Fin 2) (Fin l)) :
    secondSectionAxis R g (Ideal.Quotient.mk _ p) =
      secondOrderedAxis R (sectionEval R (Fin 2) (Fin l) g p) := rfl

private theorem firstAssigned_injective : Function.Injective (firstAssigned (l := l)) := by
  intro f g h
  funext i
  have he : f i = 0 ↔ g i = 0 := by
    rw [← mem_firstAssigned, ← mem_firstAssigned, h]
  by_cases hf : f i = 0
  · rw [hf, he.mp hf]
  · have hg : g i ≠ 0 := fun z ↦ hf (he.mpr z)
    rw [Fin.eq_one_of_ne_zero _ hf, Fin.eq_one_of_ne_zero _ hg]

/-- The nonzero coefficient of the restricted positive boundary polynomial on its own section. -/
def positiveAxisCoefficient (f : Fin l → Fin 2) (h : ℕ) : V :=
  (-1) ^ (smallestAssigned f h).card * Δ ^ (remainingAssigned f h).card

private theorem positiveAxisCoefficient_ne_zero [IsDomain R] (f : Fin l → Fin 2) (h : ℕ) :
    positiveAxisCoefficient R f h ≠ 0 := by
  have hd : Δ ≠ 0 := sub_ne_zero.mpr (X_injective.ne (show (0 : Fin 2) ≠ 1 by decide))
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hd)

/-- On the second axis, the positive formula (91) has one horizontal monomial.
It survives precisely on assignments containing all the first-assigned labels. -/
theorem secondSectionAxis_basisElement_pos (f g : Fin l → Fin 2) {h : ℕ} (hh : 0 < h) :
    secondSectionAxis R g (basisElement R f 0 h) =
      if firstAssigned f ⊆ firstAssigned g then
        Polynomial.C (positiveAxisCoefficient R f h) * Z ^ h else 0 := by
  classical
  rw [basisElement, secondSectionAxis_mk, basisPolynomial_zero_left,
    sectionEval_secondAxisPolynomial_pos R f g hh]
  simp only [map_mul, map_pow, map_prod, map_sub, secondOrderedAxis_horizontal,
    secondOrderedAxis_vertical, ite_eq_left (show True from trivial),
    ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), sub_zero]
  let S := smallestAssigned f h
  let T := remainingAssigned f h
  change Z ^ (h - S.card) *
      (∏ i ∈ S, ((if g i = 0 then 0 else Z) - Z)) *
      (∏ i ∈ T, (Polynomial.C (X (g i)) - Polynomial.C (X (1 : Fin 2)))) = _
  by_cases hfg : firstAssigned f ⊆ firstAssigned g
  · rw [ite_eq_left hfg]
    have hS : (∏ i ∈ S, ((if g i = 0 then 0 else Z) - Z)) = (-Z) ^ S.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro i hi
      have hg := (mem_firstAssigned g i).mp (hfg (smallestAssigned_subset f h hi))
      rw [ite_eq_left hg, zero_sub]
    have hT : (∏ i ∈ T, (Polynomial.C (X (g i)) - Polynomial.C (X (1 : Fin 2)))) =
        (Polynomial.C Δ) ^ T.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro i hi
      have hi' : i ∈ firstAssigned f := (Finset.mem_sdiff.mp hi).1
      rw [(mem_firstAssigned g i).mp (hfg hi'), map_sub]
    have hle : S.card ≤ h := by
      change (smallestAssigned f h).card ≤ h
      rw [card_smallestAssigned]
      exact Nat.min_le_left _ _
    have hneg : (-Z) ^ S.card = Polynomial.C ((-1 : V) ^ S.card) * Z ^ S.card := by
      have hc : Polynomial.C (-1 : V) = (-1 : P) := by rw [map_neg, map_one]
      calc
        _ = (-1 : P) ^ S.card * Z ^ S.card := neg_pow Z S.card
        _ = _ := congrArg (fun t : P ↦ t * Z ^ S.card)
          ((congrArg (fun t : P ↦ t ^ S.card) hc).symm.trans
            (map_pow (Polynomial.C : V →+* P) (-1 : V) S.card).symm)
    rw [hS, hT, hneg, ← map_pow (Polynomial.C : V →+* P)]
    calc
      _ = (Polynomial.C ((-1 : V) ^ S.card) * Polynomial.C (Δ ^ T.card)) *
          (Z ^ (h - S.card) * Z ^ S.card) := by ac_rfl
      _ = _ := by rw [← map_mul, ← pow_add, Nat.sub_add_cancel hle]; rfl
  · rw [ite_eq_right hfg]
    have hn : ¬ ∀ i ∈ firstAssigned f, i ∈ firstAssigned g := hfg
    push Not at hn
    obtain ⟨i, hi, hgi⟩ := hn
    have hgne : g i ≠ 0 := fun hz ↦ hgi ((mem_firstAssigned g i).mpr hz)
    have hg : g i = 1 := Fin.eq_one_of_ne_zero _ hgne
    by_cases hSi : i ∈ S
    · have hz : (∏ j ∈ S, ((if g j = 0 then 0 else Z) - Z)) = 0 :=
        Finset.prod_eq_zero hSi (by rw [ite_eq_right hgne, sub_self])
      rw [hz, mul_zero, zero_mul]
    · have hTi : i ∈ T := Finset.mem_sdiff.mpr ⟨hi, hSi⟩
      have hterm : Polynomial.C (X (g i) : V) - Polynomial.C (X (1 : Fin 2) : V) = 0 := by
        rw [hg]
        exact sub_self _
      have hz : (∏ j ∈ T, (Polynomial.C (X (g j) : V) - Polynomial.C (X (1 : Fin 2) : V))) = 0 :=
        Finset.prod_eq_zero hTi hterm
      rw [hz, mul_zero]

/-- The restriction of the constant formula (90) on a section, with values in the vertical ring. -/
def constantAxisCoefficient (f g : Fin l → Fin 2) : V :=
  if hl : 0 < l then
    let i₀ : Fin l := ⟨0, hl⟩
    (∏ j ∈ differentAssigned f i₀, (X (g j) - X (g i₀))) *
      if f i₀ = 0 then X (g i₀) - X 1 else 1
  else 1

/-- The constant formula (90) has no horizontal variables on any section. -/
theorem secondSectionAxis_basisElement_zero (f g : Fin l → Fin 2) :
    secondSectionAxis R g (basisElement R f 0 0) = Polynomial.C (constantAxisCoefficient R f g) := by
  rw [basisElement, secondSectionAxis_mk, basisPolynomial_zero_zero]
  by_cases hl : 0 < l
  · rw [sectionEval_constantPolynomial_pos R f g hl, constantAxisCoefficient, dite_eq_left hl]
    dsimp only
    split <;> simp_all only [map_mul, map_sub, map_prod, map_one, secondOrderedAxis_vertical]
  · simp [constantAxisCoefficient, constantPolynomial, hl]

private theorem constantAxisCoefficient_diag_ne_zero [IsDomain R] (f : Fin l → Fin 2) :
    constantAxisCoefficient R f f ≠ 0 := by
  by_cases hl : 0 < l
  · rw [constantAxisCoefficient, dite_eq_left hl]
    let i₀ : Fin l := ⟨0, hl⟩
    change (∏ j ∈ differentAssigned f i₀, (X (f j) - X (f i₀))) *
      (if f i₀ = 0 then X (f i₀) - X 1 else 1) ≠ 0
    apply mul_ne_zero
    · apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      exact sub_ne_zero.mpr (X_injective.ne (Finset.mem_filter.mp hj).2.2)
    · by_cases hf : f i₀ = 0
      · rw [ite_eq_left hf, hf]
        exact sub_ne_zero.mpr (X_injective.ne (by decide : (0 : Fin 2) ≠ 1))
      · rw [ite_eq_right hf]
        exact one_ne_zero
  · rw [constantAxisCoefficient, dite_eq_right hl]
    exact one_ne_zero

private theorem assignment_eq_of_differentAssigned_eq (f g : Fin l → Fin 2) (i₀ : Fin l)
    (h₀ : f i₀ = g i₀) (hD : differentAssigned f i₀ = differentAssigned g i₀) : f = g := by
  funext i
  by_cases hi : i = i₀
  · simpa [hi] using h₀
  · have he : f i ≠ f i₀ ↔ g i ≠ g i₀ := by
      have hm := congrArg (fun s : Finset (Fin l) ↦ i ∈ s) hD
      simpa [differentAssigned, hi] using hm
    by_cases hf : f i = f i₀
    · have hg : g i = g i₀ := by
        by_contra h
        exact (he.mpr h) hf
      rw [hf, hg, h₀]
    · have hg := he.mp hf
      by_cases h : f i₀ = 0
      · have hg₀ : g i₀ = 0 := h₀.symm.trans h
        have hf' : f i ≠ 0 := by rwa [h] at hf
        have hg' : g i ≠ 0 := by rwa [hg₀] at hg
        rw [Fin.eq_one_of_ne_zero _ hf', Fin.eq_one_of_ne_zero _ hg']
      · have hf₁ : f i₀ = 1 := Fin.eq_one_of_ne_zero _ h
        have hg₁ : g i₀ = 1 := h₀.symm.trans hf₁
        have hf' : f i ≠ 1 := by rwa [hf₁] at hf
        have hg' : g i ≠ 1 := by rwa [hg₁] at hg
        rw [(fin_two_cases _).resolve_right hf', (fin_two_cases _).resolve_right hg']

private def constantAxisRank (f : Fin l → Fin 2) : ℕ :=
  if hl : 0 < l then
    let i₀ : Fin l := ⟨0, hl⟩
    (if f i₀ = 0 then l + 1 else 0) + (differentAssigned f i₀).card
  else 0

private theorem constantAxisCoefficient_eq_zero_of_not_subset (f g : Fin l → Fin 2)
    (hl : 0 < l) (i₀ : Fin l) (hi₀ : i₀.val = 0)
    (hD : ¬ differentAssigned f i₀ ⊆ differentAssigned g i₀) : constantAxisCoefficient R f g = 0 := by
  have he : i₀ = ⟨0, hl⟩ := Fin.ext hi₀
  subst i₀
  let i₀ : Fin l := ⟨0, hl⟩
  have hn : ¬ ∀ j ∈ differentAssigned f i₀, j ∈ differentAssigned g i₀ := hD
  push Not at hn
  obtain ⟨j, hj, hjg⟩ := hn
  have hji : j ≠ i₀ := (Finset.mem_filter.mp hj).2.1
  have hjEq : g j = g i₀ := by
    by_contra hz
    exact hjg (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, hz⟩)
  have hz : (∏ k ∈ differentAssigned f i₀, (X (g k) - X (g i₀) : V)) = 0 :=
    Finset.prod_eq_zero hj (by rw [hjEq, sub_self])
  rw [constantAxisCoefficient, dite_eq_left hl]
  change _ * _ = 0
  rw [hz, zero_mul]

private theorem constantAxisCoefficient_upper (f g : Fin l → Fin 2)
    (hle : constantAxisRank g ≤ constantAxisRank f) (hne : f ≠ g) : constantAxisCoefficient R f g = 0 := by
  by_cases hl : 0 < l
  · let i₀ : Fin l := ⟨0, hl⟩
    have hrank : (if g i₀ = 0 then l + 1 else 0) + (differentAssigned g i₀).card ≤
        (if f i₀ = 0 then l + 1 else 0) + (differentAssigned f i₀).card := by
      simpa only [constantAxisRank, dite_eq_left hl] using hle
    by_cases hF : f i₀ = 0 <;> by_cases hG : g i₀ = 0
    · have hCard : (differentAssigned g i₀).card ≤ (differentAssigned f i₀).card := by
        rw [ite_eq_left hF, ite_eq_left hG] at hrank
        omega
      apply constantAxisCoefficient_eq_zero_of_not_subset R f g hl i₀ rfl
      intro hsub
      exact hne (assignment_eq_of_differentAssigned_eq f g i₀ (hF.trans hG.symm)
        (Finset.eq_of_subset_of_card_le hsub hCard))
    · rw [constantAxisCoefficient, dite_eq_left hl]
      change _ * (if f i₀ = 0 then X (g i₀) - X 1 else (1 : V)) = 0
      rw [ite_eq_left hF, Fin.eq_one_of_ne_zero _ hG, sub_self, mul_zero]
    · have hBound : (differentAssigned f i₀).card ≤ l := by
        simpa using Finset.card_le_univ (differentAssigned f i₀)
      rw [ite_eq_right hF, ite_eq_left hG, zero_add] at hrank
      omega
    · have hCard : (differentAssigned g i₀).card ≤ (differentAssigned f i₀).card := by
        simpa only [ite_eq_right hF, ite_eq_right hG, zero_add] using hrank
      apply constantAxisCoefficient_eq_zero_of_not_subset R f g hl i₀ rfl
      intro hsub
      exact hne (assignment_eq_of_differentAssigned_eq f g i₀
        ((Fin.eq_one_of_ne_zero _ hF).trans (Fin.eq_one_of_ne_zero _ hG).symm)
        (Finset.eq_of_subset_of_card_le hsub hCard))
  · exfalso
    apply hne
    funext i
    exact False.elim (hl (Nat.zero_lt_of_lt i.isLt))

private def axisWeight (h : ℕ) (f g : Fin l → Fin 2) : V :=
  if h = 0 then constantAxisCoefficient R f g else
    if firstAssigned f ⊆ firstAssigned g then positiveAxisCoefficient R f h else 0

private theorem secondSectionAxis_basisElement (f g : Fin l → Fin 2) (h : ℕ) :
    secondSectionAxis R g (basisElement R f 0 h) = Polynomial.C (axisWeight R h f g) * Z ^ h := by
  by_cases hh : h = 0
  · subst h
    simp [axisWeight, secondSectionAxis_basisElement_zero]
  · rw [secondSectionAxis_basisElement_pos R f g (Nat.pos_of_ne_zero hh)]
    by_cases hfg : firstAssigned f ⊆ firstAssigned g <;> simp [axisWeight, hh, hfg]

private theorem solve_axisWeights [IsDomain R] (h : ℕ) (c : (Fin l → Fin 2) → V)
    (hs : ∀ g, ∑ f, c f * axisWeight R h f g = 0) : ∀ f, c f = 0 := by
  classical
  by_cases hh : h = 0
  · subst h
    refine coeff_eq_zero_of_triangular_sum constantAxisRank (constantAxisCoefficient R)
      (constantAxisCoefficient_diag_ne_zero R) (constantAxisCoefficient_upper R) c ?_
    simpa [axisWeight] using hs
  · let w (f g : Fin l → Fin 2) : V :=
      if firstAssigned f ⊆ firstAssigned g then positiveAxisCoefficient R f h else 0
    refine coeff_eq_zero_of_triangular_sum (fun f ↦ (firstAssigned f).card) w ?_ ?_ c ?_
    · intro i
      simpa [w] using positiveAxisCoefficient_ne_zero R i h
    · intro i j hle hij
      have hn : ¬ firstAssigned i ⊆ firstAssigned j := fun hsub ↦
        hij (firstAssigned_injective (Finset.eq_of_subset_of_card_le hsub hle))
      simp [w, hn]
    · simpa [w, axisWeight, hh] using hs

@[simp]
private theorem secondOrderedAxis_firstHorizontal :
    secondOrderedAxis R (X ((0 : Fin 2), false)) = 0 := by
  simp

@[simp]
private theorem secondOrderedAxis_secondHorizontal :
    secondOrderedAxis R (X ((1 : Fin 2), false)) = Z := by
  simp

private theorem secondSectionAxis_basisElement_posFirst (f g : Fin l → Fin 2) {i j : ℕ}
    (hi : 0 < i) : secondSectionAxis R g (basisElement R f i j) = 0 := by
  cases j with
  | zero =>
    rw [basisElement, secondSectionAxis_mk, basisPolynomial_zero_right R f hi]
    simp only [map_mul, x, sectionEval_original, secondOrderedAxis_firstHorizontal, zero_mul]
  | succ j =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [basisElement, secondSectionAxis_mk, basisPolynomial_succ_succ]
    simp only [map_mul, x, sectionEval_original, secondOrderedAxis_firstHorizontal, zero_mul]

private def originalProduct : A := Ideal.Quotient.mk _ (x R (Fin l) 0 * x R (Fin l) 1)

private theorem basisElement_shift (f : Fin l → Fin 2) (m i j : ℕ) (hi : m ≤ i) (hj : m ≤ j) :
    basisElement R f i j = originalProduct (l := l) R ^ m * basisElement R f (i - m) (j - m) := by
  induction m generalizing i j with
  | zero => simp
  | succ m ih =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hstep : basisElement R f (i + 1) (j + 1) =
        originalProduct (l := l) R * basisElement R f i j := by
      simp [basisElement, originalProduct, basisPolynomial_succ_succ]
    have hi' : i.succ - (m + 1) = i - m := by omega
    have hj' : j.succ - (m + 1) = j - m := by omega
    rw [hstep, ih i j (by omega) (by omega), pow_succ', mul_assoc, hi', hj']

private theorem eq_zero_of_originalProduct_pow_mul_eq_zero [IsDomain R] (m : ℕ) (a : A)
    (h : originalProduct (l := l) R ^ m * a = 0) : a = 0 := by
  apply toSections_injective R (Fin 2) (Fin l)
  funext g
  change restrict R (Fin 2) (Fin l) g a = 0
  have hz := congrArg (restrict R (Fin 2) (Fin l) g) h
  have hprod : restrict R (Fin 2) (Fin l) g (originalProduct (l := l) R) =
      (X ((0 : Fin 2), false) * X ((1 : Fin 2), false) : OrderedRing R (Fin 2)) := by
    simp [originalProduct, x]
  rw [map_mul, map_pow, map_zero, hprod] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero m (mul_ne_zero (X_ne_zero _) (X_ne_zero _)))

private theorem sum_eq_univ_of_embedded_support {ι σ D : Type*} [Fintype ι] [AddCommMonoid D]
    (s : Finset σ) (e : ι ↪ σ) (p : σ → D)
    (hs : ∀ i ∈ s, i ∉ Set.range e → p i = 0) (he : ∀ j, e j ∉ s → p (e j) = 0) :
    ∑ i ∈ s, p i = ∑ j, p (e j) := by
  classical
  let t := Finset.univ.map e
  have ht : ∀ i, i ∈ t ↔ i ∈ Set.range e := by
    intro i
    simp [t]
  calc
    _ = ∑ i ∈ s ∪ t, p i := by
      apply Finset.sum_subset Finset.subset_union_left
      intro i hi hin
      have hit := (Finset.mem_union.mp hi).resolve_left hin
      obtain ⟨j, rfl⟩ := (ht i).mp hit
      exact he j hin
    _ = ∑ i ∈ t, p i := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro i hi hin
      exact hs i ((Finset.mem_union.mp hi).resolve_right hin) (mt (ht i).mpr hin)
    _ = _ := Finset.sum_map Finset.univ e p

private def flipVertical : V ≃ₐ[R] V := renameEquiv R exchangeLabel

private theorem exchangePolygraph_verticalCoordinates (c : V) :
    exchangePolygraph R (verticalCoordinates R (Fin 2) (Fin l) c) =
      verticalCoordinates R (Fin 2) (Fin l) (flipVertical R c) := by
  let a := verticalCoordinates R (Fin 2) (Fin l)
  have h : (exchangePolygraph R).toAlgHom.comp a = a.comp (flipVertical R).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    have hx (j : Fin 2) : a (X j) = Ideal.Quotient.mk (relations R (Fin 2) (Fin l)) (y R (Fin l) j) := by
      change Ideal.Quotient.mk _ (rename Sum.inl (rename (fun k : Fin 2 ↦ (k, true)) (X j))) = _
      rw [rename_X, rename_X]
    have hf : flipVertical R (X i) = X (exchangeLabel i) := by simp [flipVertical]
    change exchangePolygraph R (a (X i)) = a (flipVertical R (X i))
    rw [hf, hx, exchangePolygraph_mk, exchangeCoordinates_y, hx]
  exact DFunLike.congr_fun h c

private theorem exchangePolygraph_smul (c : V) (p : A) :
    exchangePolygraph R (c • p) = flipVertical R c • exchangePolygraph R p := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  change exchangePolygraph R (verticalCoordinates R (Fin 2) (Fin l) c) * exchangePolygraph R p = _
  rw [exchangePolygraph_verticalCoordinates]
  rfl

private theorem secondSectionAxis_exchange_basisElement_zeroSecond (f g : Fin l → Fin 2) (h : ℕ) :
    secondSectionAxis R g (exchangePolygraph R (basisElement R f (h + 1) 0)) =
      Polynomial.C (axisWeight R h (exchangeAssignment f) g) * Z ^ (h + 1) := by
  have hPoly : exchangeCoordinates R (basisPolynomial R f (h + 1) 0) =
      x R (Fin l) 1 * basisPolynomial R (exchangeAssignment f) 0 h := by
    rw [basisPolynomial_zero_right R f (Nat.succ_pos h), map_mul, exchangeCoordinates_x,
      exchangeLabel_zero, exchangeCoordinates_apply_apply, Nat.succ_sub_one]
  have hBasis : exchangePolygraph R (basisElement R f (h + 1) 0) =
      Ideal.Quotient.mk (relations R (Fin 2) (Fin l)) (x R (Fin l) 1) *
        basisElement R (exchangeAssignment f) 0 h := by
    rw [basisElement, exchangePolygraph_mk, hPoly, map_mul]
    rfl
  rw [hBasis, map_mul, secondSectionAxis_mk, x, sectionEval_original,
    secondOrderedAxis_secondHorizontal, secondSectionAxis_basisElement, pow_succ']
  ac_rfl

private theorem secondSectionAxis_exchange_basisElement_pos_pos (f g : Fin l → Fin 2) {i j : ℕ}
    (hi : 0 < i) (hj : 0 < j) : secondSectionAxis R g (exchangePolygraph R (basisElement R f i j)) = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have he : exchangeCoordinates R (basisPolynomial R f (i + 1) (j + 1)) =
      (x R (Fin l) 1 * x R (Fin l) 0) * exchangeCoordinates R (basisPolynomial R f i j) := by
    rw [basisPolynomial_succ_succ]
    calc
      _ = exchangeCoordinates R (x R (Fin l) 0 * x R (Fin l) 1) *
          exchangeCoordinates R (basisPolynomial R f i j) := map_mul (exchangeCoordinates R) _ _
      _ = _ := by
        rw [map_mul (exchangeCoordinates R), exchangeCoordinates_x, exchangeCoordinates_x,
          exchangeLabel_zero, exchangeLabel_one]
  rw [basisElement, exchangePolygraph_mk, he]
  simp only [secondSectionAxis_mk, map_mul, x, sectionEval_original, secondOrderedAxis_firstHorizontal,
    mul_zero, zero_mul]

private abbrev BasisIdx (l : ℕ) := (Fin l → Fin 2) × ℕ × ℕ

private def shiftedBasis (m : ℕ) (j : BasisIdx l) : A :=
  basisElement R j.1 (j.2.1 - m) (j.2.2 - m)

private def rightIndex (m h : ℕ) : (Fin l → Fin 2) ↪ BasisIdx l where
  toFun f := (f, m, m + h)
  inj' _ _ he := congrArg Prod.fst he

private def leftIndex (m h : ℕ) : (Fin l → Fin 2) ↪ BasisIdx l where
  toFun f := (exchangeAssignment f, m + h + 1, m)
  inj' f g he := by
    have hs : exchangeAssignment f = exchangeAssignment g := congrArg Prod.fst he
    simpa only [exchangeAssignment_apply_apply] using congrArg exchangeAssignment hs

private theorem coeff_sum_eq_zero (s : Finset (BasisIdx l)) (c : BasisIdx l → V)
    (p : BasisIdx l → A) (h : ∑ i ∈ s, c i • p i = 0) (g : Fin l → Fin 2) (d : ℕ) :
    ∑ i ∈ s, c i * (secondSectionAxis R g (p i)).coeff d = 0 := by
  let e := (Polynomial.lcoeff V d).comp (secondSectionAxis R g).toLinearMap
  have he := congrArg e h
  rw [map_sum, map_zero] at he
  simp only [map_smul, smul_eq_mul] at he
  exact he

private theorem eliminate_shifted_on_right [IsDomain R] (s : Finset (BasisIdx l)) (c : BasisIdx l → V)
    (hcs : ∀ i ∉ s, c i = 0) (m : ℕ)
    (hsmall : ∀ i, min i.2.1 i.2.2 < m → c i = 0)
    (hshifted : ∑ i ∈ s, c i • shiftedBasis R m i = 0) (h : ℕ) :
    ∀ f, c (rightIndex m h f) = 0 := by
  classical
  apply solve_axisWeights R h
  intro g
  let e : (Fin l → Fin 2) ↪ BasisIdx l := rightIndex m h
  let p (i : BasisIdx l) := c i * (secondSectionAxis R g (shiftedBasis R m i)).coeff h
  have hsum : ∑ i ∈ s, p i = 0 := coeff_sum_eq_zero R s c _ hshifted g h
  have hsOff : ∀ i ∈ s, i ∉ Set.range e → p i = 0 := by
    rintro ⟨f, i, j⟩ _ hOff
    by_cases hmin : m ≤ min i j
    · have hi : m ≤ i := hmin.trans (min_le_left _ _)
      have hj : m ≤ j := hmin.trans (min_le_right _ _)
      by_cases hi' : i = m
      · subst i
        have hj' : h ≠ j - m := by
          intro he
          apply hOff
          exact ⟨f, show (f, m, m + h) = (f, m, j) from by rw [he]; congr 2; omega⟩
        change c (f, m, j) * (secondSectionAxis R g (basisElement R f (m - m) (j - m))).coeff h = 0
        rw [Nat.sub_self, secondSectionAxis_basisElement, Polynomial.coeff_C_mul_X_pow,
          ite_eq_right hj', mul_zero]
      · have hiPos : 0 < i - m := by omega
        change c (f, i, j) * (secondSectionAxis R g (basisElement R f (i - m) (j - m))).coeff h = 0
        rw [secondSectionAxis_basisElement_posFirst R _ _ hiPos, Polynomial.coeff_zero, mul_zero]
    · have hz := hsmall (f, i, j) (show min i j < m from Nat.lt_of_not_ge hmin)
      dsimp only [p]
      rw [hz, zero_mul]
  have hEmb (f : Fin l → Fin 2) : p (e f) = c (e f) * axisWeight R h f g := by
    change c (e f) * (secondSectionAxis R g (basisElement R f (m - m) (m + h - m))).coeff h = _
    rw [Nat.sub_self, Nat.add_sub_cancel_left, secondSectionAxis_basisElement,
      Polynomial.coeff_C_mul_X_pow, ite_eq_left (show h = h from rfl)]
  have heq := sum_eq_univ_of_embedded_support s e p hsOff (fun f hf ↦ by
    change c (e f) * (secondSectionAxis R g (shiftedBasis R m (e f))).coeff h = 0
    rw [hcs _ hf, zero_mul])
  simpa only [hEmb] using heq.symm.trans hsum

private theorem eliminate_shifted_on_left [IsDomain R] (s : Finset (BasisIdx l)) (c : BasisIdx l → V)
    (hcs : ∀ i ∉ s, c i = 0) (m : ℕ)
    (hsmall : ∀ i, min i.2.1 i.2.2 < m → c i = 0)
    (hright : ∀ i, i.2.1 = m → c i = 0)
    (hshifted : ∑ i ∈ s, c i • shiftedBasis R m i = 0) (h : ℕ) :
    ∀ f, c (leftIndex m h f) = 0 := by
  classical
  let e : (Fin l → Fin 2) ↪ BasisIdx l := leftIndex m h
  let c' (i : BasisIdx l) := flipVertical R (c i)
  have hshifted' : ∑ i ∈ s, c' i • exchangePolygraph R (shiftedBasis R m i) = 0 := by
    simpa only [map_sum, map_zero, exchangePolygraph_smul, c'] using
      congrArg (exchangePolygraph R) hshifted
  suffices hZero : ∀ f, c' (e f) = 0 by
    intro f
    apply (flipVertical R).injective
    rw [map_zero]
    exact hZero f
  apply solve_axisWeights R h
  intro g
  let p (i : BasisIdx l) := c' i * (secondSectionAxis R g (exchangePolygraph R (shiftedBasis R m i))).coeff (h + 1)
  have hsum : ∑ i ∈ s, p i = 0 := coeff_sum_eq_zero R s c' _ hshifted' g (h + 1)
  have hzero (i : BasisIdx l) (hz : c i = 0) : p i = 0 := by
    dsimp only [p, c']
    rw [hz, map_zero, zero_mul]
  have hsOff : ∀ i ∈ s, i ∉ Set.range e → p i = 0 := by
    rintro ⟨f, i, j⟩ _ hOff
    by_cases hmin : m ≤ min i j
    · have hi : m ≤ i := hmin.trans (min_le_left _ _)
      have hj : m ≤ j := hmin.trans (min_le_right _ _)
      by_cases hi' : i = m
      · exact hzero _ (hright _ hi')
      · have hiPos : 0 < i - m := by omega
        by_cases hj' : j = m
        · subst j
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hiPos.ne'
          have hki : i - m = k + 1 := hk
          have hk' : h + 1 ≠ k + 1 := by
            intro he
            apply hOff
            refine ⟨exchangeAssignment f, ?_⟩
            change (exchangeAssignment (exchangeAssignment f), m + h + 1, m) = (f, i, m)
            rw [exchangeAssignment_apply_apply]
            have hEq : m + h + 1 = i := by omega
            rw [hEq]
          change c' (f, i, m) * (secondSectionAxis R g
            (exchangePolygraph R (basisElement R f (i - m) (m - m)))).coeff (h + 1) = 0
          rw [Nat.sub_self, hki, secondSectionAxis_exchange_basisElement_zeroSecond,
            Polynomial.coeff_C_mul_X_pow, ite_eq_right hk', mul_zero]
        · have hjPos : 0 < j - m := by omega
          change c' (f, i, j) * (secondSectionAxis R g
            (exchangePolygraph R (basisElement R f (i - m) (j - m)))).coeff (h + 1) = 0
          rw [secondSectionAxis_exchange_basisElement_pos_pos R _ _ hiPos hjPos,
            Polynomial.coeff_zero, mul_zero]
    · exact hzero _ (hsmall (f, i, j) (show min i j < m from Nat.lt_of_not_ge hmin))
  have hEmb (f : Fin l → Fin 2) : p (e f) = c' (e f) * axisWeight R h f g := by
    change c' (e f) * (secondSectionAxis R g (exchangePolygraph R
      (basisElement R (exchangeAssignment f) (m + h + 1 - m) (m - m)))).coeff (h + 1) = _
    have hm : m + h + 1 - m = h + 1 := by omega
    rw [Nat.sub_self, hm, secondSectionAxis_exchange_basisElement_zeroSecond,
      Polynomial.coeff_C_mul_X_pow, ite_eq_left (show h + 1 = h + 1 from rfl), exchangeAssignment_apply_apply]
  have heq := sum_eq_univ_of_embedded_support s e p hsOff (fun f hf ↦ hzero _ (hcs _ hf))
  simpa only [hEmb] using heq.symm.trans hsum

/-- Haiman's rank-two family is linearly independent over the vertical polynomial ring. -/
theorem linearIndependent_basisElements [IsDomain R] :
    LinearIndependent V
      (fun i : (Fin l → Fin 2) × ℕ × ℕ ↦ basisElement R i.1 i.2.1 i.2.2) := by
  classical
  rw [linearIndependent_iff'']
  intro s c hcs hsum
  have hzero (m : ℕ) : ∀ i : BasisIdx l, min i.2.1 i.2.2 = m → c i = 0 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      have hsmall (i : BasisIdx l) (hi : min i.2.1 i.2.2 < m) : c i = 0 :=
        ih _ hi i rfl
      have hFac : originalProduct (l := l) R ^ m * (∑ i ∈ s, c i • shiftedBasis R m i) = 0 := by
        rw [Finset.mul_sum, ← hsum]
        apply Finset.sum_congr rfl
        rintro ⟨f, i, j⟩ _
        by_cases hm : m ≤ min i j
        · change originalProduct (l := l) R ^ m * (c (f, i, j) •
              basisElement R f (i - m) (j - m)) = c (f, i, j) • basisElement R f i j
          rw [basisElement_shift R f m i j (hm.trans (min_le_left _ _)) (hm.trans (min_le_right _ _))]
          exact Algebra.mul_smul_comm _ _ _
        · have hz := hsmall (f, i, j) (show min i j < m from Nat.lt_of_not_ge hm)
          rw [hz]
          exact (congrArg (fun a : A ↦ originalProduct (l := l) R ^ m * a)
            (zero_smul V (shiftedBasis R m (f, i, j)))).trans
            ((mul_zero _).trans (zero_smul V (basisElement R f i j)).symm)
      have hshifted : ∑ i ∈ s, c i • shiftedBasis R m i = 0 :=
        eq_zero_of_originalProduct_pow_mul_eq_zero R m _ hFac
      have hright (i : BasisIdx l) (hi : i.2.1 = m) : c i = 0 := by
        obtain ⟨f, i, j⟩ := i
        change i = m at hi
        subst i
        by_cases hj : m ≤ j
        · have hr := eliminate_shifted_on_right R s c hcs m hsmall hshifted (j - m) f
          change c (f, m, m + (j - m)) = 0 at hr
          rwa [Nat.add_sub_of_le hj] at hr
        · exact hsmall (f, m, j) (by omega : min m j < m)
      rintro ⟨f, i, j⟩ hmin
      change min i j = m at hmin
      by_cases hi : i = m
      · exact hright _ hi
      · have hj : j = m := by omega
        subst j
        have hleft := eliminate_shifted_on_left R s c hcs m hsmall hright hshifted
          (i - m - 1) (exchangeAssignment f)
        change c (exchangeAssignment (exchangeAssignment f), m + (i - m - 1) + 1, m) = 0 at hleft
        have he : m + (i - m - 1) + 1 = i := by omega
        rwa [exchangeAssignment_apply_apply, he] at hleft
  exact fun i ↦ hzero _ i rfl

end QtSelection.Geometry.Polygraph.RankTwo
