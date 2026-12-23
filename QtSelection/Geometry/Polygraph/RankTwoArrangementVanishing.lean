import QtSelection.Geometry.Polygraph.RankTwoArrangementNonvanishing

/-!
# Vanishing on the rank-two arrangements with one original label
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph.RankTwo

universe u

variable (R : Type u) [CommRing R] {l : ℕ}

private def evalWithZeros (T : Finset (Fin 2)) (g : Fin l → Fin 2) :
    AmbientRing R (Fin 2) (Fin l) →ₐ[R] OrderedRing R (Fin 2) :=
  (eraseHorizontal R (Fin 2) T).comp (sectionEval R (Fin 2) (Fin l) g)

@[simp] private theorem evalWithZeros_x (T : Finset (Fin 2)) (g : Fin l → Fin 2) (s : Fin 2) :
    evalWithZeros R T g (x R (Fin l) s) = if s ∈ T then 0 else X (s, false) := by
  simp [evalWithZeros]

@[simp] private theorem evalWithZeros_y (T : Finset (Fin 2)) (g : Fin l → Fin 2) (s : Fin 2) :
    evalWithZeros R T g (y R (Fin l) s) = X (s, true) := by
  simp [evalWithZeros]

@[simp] private theorem evalWithZeros_a (T : Finset (Fin 2)) (g : Fin l → Fin 2) (i : Fin l) :
    evalWithZeros R T g (a R i) = if g i ∈ T then 0 else X (g i, false) := by
  simp [evalWithZeros]

@[simp] private theorem evalWithZeros_b (T : Finset (Fin 2)) (g : Fin l → Fin 2) (i : Fin l) :
    evalWithZeros R T g (b R i) = X (g i, true) := by
  simp [evalWithZeros]

/-- Positive first exponent gives the indicated horizontal factor. -/
theorem x_first_dvd_basisPolynomial (f : Fin l → Fin 2) (e₁ e₂ : ℕ) (h₁ : 0 < e₁) :
    x R (Fin l) 0 ∣ basisPolynomial R f e₁ e₂ := by
  cases e₁ with
  | zero => exact (Nat.lt_irrefl 0 h₁).elim
  | succ e₁ =>
    cases e₂ with
    | zero =>
      rw [basisPolynomial_zero_right R f h₁]
      exact dvd_mul_right _ _
    | succ e₂ =>
      rw [basisPolynomial_succ_succ, mul_assoc]
      exact dvd_mul_right _ _

private theorem constantPolynomial_vanishes_of_prefix_one (T : Finset (Fin 2))
    (f g : Fin l → Fin 2) (k : ℕ) (hg : ∀ i ∈ labelPrefix l k, g i = 1)
    (hf : (0 : Fin 2) ∈ prefixImage f k) :
    evalWithZeros R T g (constantPolynomial R f) = 0 := by
  obtain ⟨i, hi, hfi⟩ := Finset.mem_image.mp hf
  have hi' : i.val < k := (mem_labelPrefix _ _).mp hi
  have hl : 0 < l := (Nat.zero_le i.val).trans_lt i.isLt
  let i₀ : Fin l := ⟨0, hl⟩
  have hi₀ : i₀ ∈ labelPrefix l k := (mem_labelPrefix _ _).mpr ((Nat.zero_le i.val).trans_lt hi')
  rw [constantPolynomial, dite_eq_left hl]
  by_cases hfa : f i₀ = 0
  · simp [i₀, hfa, hg i₀ hi₀]
  · have hD : i ∈ differentAssigned f i₀ := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hfa (h ▸ hfi),
        fun h ↦ hfa (h.symm.trans hfi)⟩
    have hFactor : evalWithZeros R T g (b R i - b R i₀) = 0 := by
      simp [hg i hi, hg i₀ hi₀]
    change evalWithZeros R T g ((∏ j ∈ differentAssigned f i₀, (b R j - b R i₀)) * _) = 0
    rw [map_mul, map_prod, Finset.prod_eq_zero hD hFactor, zero_mul]

private theorem secondAxisPolynomial_vanishes_of_kill_first_prefix_one (T : Finset (Fin 2))
    (f g : Fin l → Fin 2) (k h : ℕ) (hT : (0 : Fin 2) ∈ T)
    (hg : ∀ i ∈ labelPrefix l k, g i = 1) (hf : (0 : Fin 2) ∈ prefixImage f k) :
    evalWithZeros R T g (secondAxisPolynomial R f h) = 0 := by
  by_cases hh : h = 0
  · simpa [secondAxisPolynomial, hh] using constantPolynomial_vanishes_of_prefix_one R T f g k hg hf
  · obtain ⟨i, hi, hfi⟩ := Finset.mem_image.mp hf
    rw [secondAxisPolynomial, ite_eq_right hh]
    simp only [map_mul, map_prod]
    by_cases hS : i ∈ smallestAssigned f h
    · have hz : evalWithZeros R T g (a R i - x R (Fin l) 0 - x R (Fin l) 1) = 0 := by
        simp [hg i hi, hT]
      rw [Finset.prod_eq_zero hS hz, mul_zero, zero_mul]
    · have hR : i ∈ remainingAssigned f h := Finset.mem_sdiff.mpr ⟨(mem_firstAssigned _ _).mpr hfi, hS⟩
      have hz : evalWithZeros R T g (b R i - y R (Fin l) 1) = 0 := by simp [hg i hi]
      rw [Finset.prod_eq_zero hR hz, mul_zero]

private theorem first_smallestAssigned_in_prefix (f : Fin l → Fin 2) (k h : ℕ) (hh : 0 < h)
    (hf : (0 : Fin 2) ∈ prefixImage f k) : ∃ i ∈ smallestAssigned f h, i ∈ labelPrefix l k := by
  obtain ⟨i, hi, hfi⟩ := Finset.mem_image.mp hf
  let A := firstAssigned f
  have hiA : i ∈ A := (mem_firstAssigned f i).mpr hfi
  have hA : A.Nonempty := ⟨i, hiA⟩
  let j := A.min' hA
  have hj : j ≤ i := A.min'_le _ hiA
  have hTake : 0 < (A.sort.take h).length := by
    rw [List.length_take, Finset.length_sort]
    exact Nat.lt_min.mpr ⟨hh, Finset.card_pos.mpr hA⟩
  have hMaj : (A.sort.take h)[0]'hTake = j := by
    rw [List.getElem_take]
    exact Finset.sorted_zero_eq_min'
  have hjS : j ∈ smallestAssigned f h := by
    rw [smallestAssigned, List.mem_toFinset, ← hMaj]
    exact List.getElem_mem _
  exact ⟨j, hjS, (mem_labelPrefix _ _).mpr (lt_of_le_of_lt hj ((mem_labelPrefix _ _).mp hi))⟩

private theorem constantPolynomial_vanishes_of_mixed_prefix (T : Finset (Fin 2))
    (f g : Fin l → Fin 2) (k : ℕ) (s : Fin 2) (hg : ∀ i ∈ labelPrefix l k, g i = s)
    (hf₀ : (0 : Fin 2) ∈ prefixImage f k) (hf₁ : (1 : Fin 2) ∈ prefixImage f k) :
    evalWithZeros R T g (constantPolynomial R f) = 0 := by
  obtain ⟨i, hi, hfi⟩ := Finset.mem_image.mp hf₀
  obtain ⟨j, hj, hfj⟩ := Finset.mem_image.mp hf₁
  have hl : 0 < l := (Nat.zero_le i.val).trans_lt i.isLt
  let i₀ : Fin l := ⟨0, hl⟩
  have hi₀ : i₀ ∈ labelPrefix l k :=
    (mem_labelPrefix _ _).mpr ((Nat.zero_le i.val).trans_lt ((mem_labelPrefix _ _).mp hi))
  have hDifferent : ∃ q ∈ labelPrefix l k, f q ≠ f i₀ := by
    by_contra! h
    exact (by decide : (0 : Fin 2) ≠ 1) (hfi.symm.trans ((h i hi).trans ((h j hj).symm.trans hfj)))
  obtain ⟨q, hq, hqf⟩ := hDifferent
  have hD : q ∈ differentAssigned f i₀ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hqf (congrArg f h), hqf⟩
  have hFactor : evalWithZeros R T g (b R q - b R i₀) = 0 := by simp [hg q hq, hg i₀ hi₀]
  rw [constantPolynomial, dite_eq_left hl]
  change evalWithZeros R T g ((∏ j ∈ differentAssigned f i₀, (b R j - b R i₀)) * _) = 0
  rw [map_mul, map_prod, Finset.prod_eq_zero hD hFactor, zero_mul]

private theorem secondAxisPolynomial_vanishes_of_kill_second_prefix_zero (T : Finset (Fin 2))
    (f g : Fin l → Fin 2) (k h : ℕ) (hh : 0 < h) (hT : (1 : Fin 2) ∈ T)
    (hg : ∀ i ∈ labelPrefix l k, g i = 0) (hf : (0 : Fin 2) ∈ prefixImage f k) :
    evalWithZeros R T g (secondAxisPolynomial R f h) = 0 := by
  obtain ⟨i, hi, hip⟩ := first_smallestAssigned_in_prefix f k h hh hf
  have hz : evalWithZeros R T g (a R i - x R (Fin l) 0 - x R (Fin l) 1) = 0 := by
    simp [hg i hip, hT]
  rw [secondAxisPolynomial, ite_eq_right hh.ne']
  simp only [map_mul, map_prod]
  rw [Finset.prod_eq_zero hi hz, mul_zero, zero_mul]

private theorem secondAxisPolynomial_vanishes_of_kill_both (T : Finset (Fin 2))
    (f g : Fin l → Fin 2) (h : ℕ) (hh : 0 < h) (hT₀ : (0 : Fin 2) ∈ T) (hT₁ : (1 : Fin 2) ∈ T) :
    evalWithZeros R T g (secondAxisPolynomial R f h) = 0 := by
  rw [secondAxisPolynomial, ite_eq_right hh.ne']
  simp only [map_mul, map_prod, map_pow, evalWithZeros_x, ite_eq_left hT₁]
  by_cases hs : (smallestAssigned f h).Nonempty
  · obtain ⟨i, hi⟩ := hs
    have hg : g i ∈ T := by
      by_cases hgi : g i = 0
      · simpa [hgi] using hT₀
      · simpa [Fin.eq_one_of_ne_zero _ hgi] using hT₁
    have hz : evalWithZeros R T g (a R i - x R (Fin l) 0 - x R (Fin l) 1) = 0 := by
      simp [hg, hT₀, hT₁]
    rw [Finset.prod_eq_zero hi hz, mul_zero, zero_mul]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.card_empty, Nat.sub_zero,
      zero_pow hh.ne', zero_mul, zero_mul]

private theorem evalWithZeros_exchangeCoordinates (T : Finset (Fin 2)) (g : Fin l → Fin 2)
    (p : AmbientRing R (Fin 2) (Fin l)) :
    evalWithZeros R T g (exchangeCoordinates R p) =
      exchangeOrderedCoordinates R (evalWithZeros R (T.image exchangeLabel) (exchangeAssignment g) p) := by
  have hmem (s : Fin 2) : s ∈ T.image exchangeLabel ↔ exchangeLabel s ∈ T := by
    constructor
    · rintro h
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
      simpa using ht
    · intro h
      exact Finset.mem_image.mpr ⟨exchangeLabel s, h, exchangeLabel_apply_apply s⟩
  suffices h : (evalWithZeros R T g).comp (exchangeCoordinates R).toAlgHom =
      (exchangeOrderedCoordinates R).toAlgHom.comp (evalWithZeros R (T.image exchangeLabel) (exchangeAssignment g)) from
    DFunLike.congr_fun h p
  apply MvPolynomial.algHom_ext
  rintro (⟨s, axis⟩ | ⟨i, axis⟩) <;> cases axis
  · change evalWithZeros R T g (exchangeCoordinates R (x R (Fin l) s)) =
      exchangeOrderedCoordinates R (evalWithZeros R (T.image exchangeLabel) (exchangeAssignment g) (x R (Fin l) s))
    rw [exchangeCoordinates_x, evalWithZeros_x, evalWithZeros_x]
    by_cases hs : exchangeLabel s ∈ T <;> simp [hmem, hs, exchangeOrderedCoordinates]
  · change evalWithZeros R T g (exchangeCoordinates R (y R (Fin l) s)) =
      exchangeOrderedCoordinates R (evalWithZeros R (T.image exchangeLabel) (exchangeAssignment g) (y R (Fin l) s))
    simp [exchangeOrderedCoordinates]
  · change evalWithZeros R T g (exchangeCoordinates R (a R i)) =
      exchangeOrderedCoordinates R (evalWithZeros R (T.image exchangeLabel) (exchangeAssignment g) (a R i))
    rw [exchangeCoordinates_a, evalWithZeros_a, evalWithZeros_a]
    by_cases hi : g i ∈ T <;> simp [hmem, hi, exchangeAssignment, exchangeOrderedCoordinates]
  · change evalWithZeros R T g (exchangeCoordinates R (b R i)) =
      exchangeOrderedCoordinates R (evalWithZeros R (T.image exchangeLabel) (exchangeAssignment g) (b R i))
    simp [exchangeAssignment, exchangeOrderedCoordinates]

private theorem positive_pair_vanishes_of_kill_second (T : Finset (Fin 2)) (f g : Fin l → Fin 2)
    {e₁ e₂ : ℕ} (h₁ : 0 < e₁) (h₂ : 0 < e₂) (hT : (1 : Fin 2) ∈ T) :
    evalWithZeros R T g (basisPolynomial R f e₁ e₂) = 0 := by
  cases e₁ with
  | zero => omega
  | succ e₁ =>
    cases e₂ with
    | zero => omega
    | succ e₂ =>
      rw [basisPolynomial_succ_succ, map_mul, map_mul, evalWithZeros_x R T g 1,
        ite_eq_left hT, mul_zero, zero_mul]

private theorem first_label_unused_of_nonvanishing (T : Finset (Fin 2)) (f g : Fin l → Fin 2)
    (e₁ e₂ k : ℕ) (hT : (0 : Fin 2) ∈ T) (hg : ∀ i ∈ labelPrefix l k, g i = 1)
    (hn : evalWithZeros R T g (basisPolynomial R f e₁ e₂) ≠ 0) :
    e₁ = 0 ∧ (0 : Fin 2) ∉ prefixImage f k := by
  have he : e₁ = 0 := by
    by_contra hne
    obtain ⟨p, hp⟩ := x_first_dvd_basisPolynomial R f e₁ e₂ (Nat.pos_of_ne_zero hne)
    apply hn
    rw [hp, map_mul, evalWithZeros_x, ite_eq_left hT, zero_mul]
  refine ⟨he, fun h ↦ hn ?_⟩
  rw [he, basisPolynomial_zero_left]
  exact secondAxisPolynomial_vanishes_of_kill_first_prefix_one R T f g k e₂ hT hg h

private theorem some_label_unused_of_kill_second_and_nonvanishing (T : Finset (Fin 2)) (f g : Fin l → Fin 2)
    (e₁ e₂ k : ℕ) (hT : (1 : Fin 2) ∈ T) (hg : ∀ i ∈ labelPrefix l k, g i = 0)
    (hn : evalWithZeros R T g (basisPolynomial R f e₁ e₂) ≠ 0) :
    (e₁ = 0 ∧ (0 : Fin 2) ∉ prefixImage f k) ∨ (e₂ = 0 ∧ (1 : Fin 2) ∉ prefixImage f k) := by
  by_cases h₁ : e₁ = 0
  · subst e₁
    by_cases h₂ : e₂ = 0
    · subst e₂
      by_cases hf₀ : (0 : Fin 2) ∈ prefixImage f k
      · refine Or.inr ⟨rfl, fun hf₁ ↦ hn ?_⟩
        rw [basisPolynomial_zero_zero]
        exact constantPolynomial_vanishes_of_mixed_prefix R T f g k 0 hg hf₀ hf₁
      · exact Or.inl ⟨rfl, hf₀⟩
    · refine Or.inl ⟨rfl, fun hf ↦ hn ?_⟩
      rw [basisPolynomial_zero_left]
      exact secondAxisPolynomial_vanishes_of_kill_second_prefix_zero R T f g k e₂
        (Nat.pos_of_ne_zero h₂) hT hg hf
  · have he₂ : e₂ = 0 := by
      by_contra h₂
      exact hn (positive_pair_vanishes_of_kill_second R T f g (Nat.pos_of_ne_zero h₁) (Nat.pos_of_ne_zero h₂) hT)
    subst e₂
    refine Or.inr ⟨rfl, fun hf ↦ hn ?_⟩
    have hT' : (0 : Fin 2) ∈ T.image exchangeLabel :=
      Finset.mem_image.mpr ⟨1, hT, exchangeLabel_one⟩
    have hg' (i : Fin l) (hi : i ∈ labelPrefix l k) : exchangeAssignment g i = 1 := by
      simp [exchangeAssignment, hg i hi]
    have hf' : (0 : Fin 2) ∈ prefixImage (exchangeAssignment f) k := by
      obtain ⟨i, hi, hfi⟩ := Finset.mem_image.mp hf
      exact Finset.mem_image.mpr ⟨i, hi, by simp [exchangeAssignment, hfi]⟩
    rw [basisPolynomial_zero_right R f (Nat.pos_of_ne_zero h₁), map_mul, evalWithZeros_exchangeCoordinates,
      basisPolynomial_zero_left, secondAxisPolynomial_vanishes_of_kill_first_prefix_one R _ _ _ k _ hT' hg' hf',
      map_zero, mul_zero]

private theorem mem_available_iff {f : Fin l → Fin 2} {e₁ e₂ r k : ℕ} {s : Fin 2} :
    s ∈ labelPrefix 2 r \ usedLabels (exponentPair e₁ e₂) f k ↔
      s ∈ labelPrefix 2 r ∧ exponentPair e₁ e₂ s = 0 ∧ s ∉ prefixImage f k := by
  simp [usedLabels, not_or]

/-- All polynomials whose indices satisfy Haiman's equation (98) vanish on the corresponding
arrangement. -/
theorem basisElement_mem_arrangementIdeal_of_count_lt (f : Fin l → Fin 2) (e₁ e₂ m r k : ℕ)
    (hCard : (labelPrefix 2 r \ usedLabels (exponentPair e₁ e₂) f k).card < m) :
    basisElement R f e₁ e₂ ∈ prefixArrangementIdeal R 2 l m r k := by
  apply (mem_prefixArrangementIdeal_iff R _).mpr
  intro c
  let g := c.val.1
  let T := c.val.2
  let A := labelPrefix 2 r \ usedLabels (exponentPair e₁ e₂) f k
  change evalWithZeros R T g (basisPolynomial R f e₁ e₂) = 0
  by_contra hn
  have hAvoid (s : Fin 2) (hs : s ∈ T) : s ∉ prefixImage g k :=
    Finset.disjoint_left.mp c.property.2.1 hs
  have hSub : T ⊆ labelPrefix 2 r := c.property.1
  have hCardT : T.card ≤ A.card := by
    by_cases hT₀ : (0 : Fin 2) ∈ T
    · have hg₁ (i : Fin l) (hi : i ∈ labelPrefix l k) : g i = 1 :=
        Fin.eq_one_of_ne_zero _ (fun h ↦ hAvoid 0 hT₀ (Finset.mem_image.mpr ⟨i, hi, h⟩))
      obtain ⟨he₁, hf₀⟩ := first_label_unused_of_nonvanishing R T f g e₁ e₂ k hT₀ hg₁ hn
      have hA₀ : (0 : Fin 2) ∈ A := mem_available_iff.mpr ⟨hSub hT₀, by simp [he₁], hf₀⟩
      apply Finset.card_le_card
      intro s hs
      by_cases h : s = 0
      · rwa [h]
      · have h' := Fin.eq_one_of_ne_zero s h
        subst s
        have he₂ : e₂ = 0 := by
          by_contra he
          apply hn
          rw [he₁, basisPolynomial_zero_left]
          exact secondAxisPolynomial_vanishes_of_kill_both R T f g e₂ (Nat.pos_of_ne_zero he) hT₀ hs
        have hf₁ : (1 : Fin 2) ∉ prefixImage f k := by
          intro h
          obtain ⟨i, hi, _⟩ := Finset.mem_image.mp h
          exact hAvoid 1 hs (Finset.mem_image.mpr ⟨i, hi, hg₁ i hi⟩)
        exact mem_available_iff.mpr ⟨hSub hs, by simp [he₂], hf₁⟩
    · by_cases hT₁ : (1 : Fin 2) ∈ T
      · have hg₀ (i : Fin l) (hi : i ∈ labelPrefix l k) : g i = 0 := by
          by_contra h
          exact hAvoid 1 hT₁ (Finset.mem_image.mpr ⟨i, hi, Fin.eq_one_of_ne_zero _ h⟩)
        have hA : A.Nonempty := by
          rcases some_label_unused_of_kill_second_and_nonvanishing R T f g e₁ e₂ k hT₁ hg₀ hn with
            ⟨he₁, hf₀⟩ | ⟨he₂, hf₁⟩
          · have hr₀ : (0 : Fin 2) ∈ labelPrefix 2 r :=
              (mem_labelPrefix _ _).mpr ((Nat.zero_le _).trans_lt ((mem_labelPrefix _ _).mp (hSub hT₁)))
            exact ⟨0, mem_available_iff.mpr ⟨hr₀, by simp [he₁], hf₀⟩⟩
          · exact ⟨1, mem_available_iff.mpr ⟨hSub hT₁, by simp [he₂], hf₁⟩⟩
        have hOnly : T ⊆ {1} := by
          intro s hs
          exact Finset.mem_singleton.mpr (Fin.eq_one_of_ne_zero s (fun h ↦ hT₀ (h ▸ hs)))
        have hCount : T.card ≤ 1 := by simpa using Finset.card_le_card hOnly
        exact hCount.trans (Finset.card_pos.mpr hA)
      · have hEmpty : T = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro s hs
          by_cases h : s = 0
          · exact hT₀ (h ▸ hs)
          · exact hT₁ (Fin.eq_one_of_ne_zero s h ▸ hs)
        simp [hEmpty]
  exact (not_le_of_gt hCard) (c.property.2.2.trans hCardT)

/-- The indexed elements satisfy the exact membership criterion in Haiman's equation (98). -/
theorem basisElement_mem_arrangementIdeal_iff [IsDomain R] (f : Fin l → Fin 2) (e₁ e₂ m r k : ℕ) :
    basisElement R f e₁ e₂ ∈ prefixArrangementIdeal R 2 l m r k ↔
      (labelPrefix 2 r \ usedLabels (exponentPair e₁ e₂) f k).card < m :=
  ⟨count_lt_of_basisElement_mem_arrangementIdeal R f e₁ e₂ m r k,
    basisElement_mem_arrangementIdeal_of_count_lt R f e₁ e₂ m r k⟩

end QtSelection.Geometry.Polygraph.RankTwo
