import QtSelection.LR.Horn.RankOnePieri

/-!
# The commuting diagonal point of the classical Horn region
-/

noncomputable section

open TauCeti

namespace QtSelection.LR.Horn

private theorem diagrams_contained_of_coefficient_pos {D E F : YoungDiagram}
    (hPos : 0 < coefficient D E F) : D ≤ F ∧ E ≤ F := by
  have hOne {D E : YoungDiagram} (h : 0 < coefficient D E F) : D ≤ F := by
    have hT : Nonempty (LRTableau D F E) := by
      by_contra hnone
      let _ : IsEmpty (LRTableau D F E) := not_nonempty_iff.mp hnone
      exact h.ne' Nat.card_of_isEmpty
    obtain ⟨T⟩ := hT
    exact T.val.le
  exact ⟨hOne hPos, hOne ((coefficient_comm D E F) ▸ hPos)⟩

private theorem position_le_of_pi_le {n : ℕ} {I K : Finset (Fin n)}
    (hCard : I.card = K.card) (h : pi I ≤ pi K) (k : Fin K.card) :
    position I (k.cast hCard.symm) ≤ position K k := by
  let j := k.cast hCard.symm
  have hRev : j.rev.val = k.rev.val := by simp [j, Fin.val_rev, hCard]
  have hU := rowLen_pi I j.rev
  have hV := rowLen_pi K k.rev
  rw [Fin.rev_rev] at hU hV
  rw [hRev] at hU
  have hIJ := QtSelection.rowLen_mono h k.rev.val
  have hJ := card_compl_filter_lt_position_add I j
  have hK := card_compl_filter_lt_position_add K k
  change (position I j).val ≤ (position K k).val
  have hj : j.val = k.val := rfl
  omega

private theorem sum_position {n : ℕ} (I : Finset (Fin n)) (s : Fin n → ℝ) :
    (∑ i : Fin I.card, s (position I i)) = ∑ i ∈ I, s i := by
  have he : Finset.univ.image (position I) = I := Finset.image_orderEmbOfFin_univ I rfl
  calc
    _ = ∑ k ∈ Finset.univ.image (position I), s k :=
      (Finset.sum_image (fun _ _ _ _ h ↦ (position I).injective h)).symm
    _ = _ := by rw [he]

private theorem sum_selection_le_of_pi_le {n : ℕ} {I K : Finset (Fin n)}
    (hCard : I.card = K.card) (h : pi I ≤ pi K)
    {s : Fin n → ℝ} (hs : Antitone s) :
    (∑ k ∈ K, s k) ≤ ∑ i ∈ I, s i := by
  rw [← sum_position K s, ← sum_position I s]
  rw [← (finCongr hCard.symm).sum_comp (fun i : Fin I.card ↦ s (position I i))]
  exact Finset.sum_le_sum fun i _ ↦ hs (position_le_of_pi_le hCard h i)

private theorem eq_sets_of_sum_selection_eq {n : ℕ} {I K : Finset (Fin n)}
    (hCard : I.card = K.card) (h : pi I ≤ pi K)
    {s : Fin n → ℝ} (hs : StrictAnti s) (he : (∑ k ∈ K, s k) = ∑ i ∈ I, s i) :
    I = K := by
  have heq : ∀ i : Fin K.card, position I (i.cast hCard.symm) = position K i := by
    intro i
    by_contra hn
    have ho := lt_of_le_of_ne (position_le_of_pi_le hCard h i) hn
    rw [← sum_position K s, ← sum_position I s,
      ← (finCongr hCard.symm).sum_comp (fun j : Fin I.card ↦ s (position I j))] at he
    have hlt : (∑ k : Fin K.card, s (position K k)) <
        ∑ k : Fin K.card, s (position I (k.cast hCard.symm)) :=
      Finset.sum_lt_sum (fun j _ ↦ hs.antitone (position_le_of_pi_le hCard h j))
        ⟨i, Finset.mem_univ i, hs ho⟩
    exact hlt.ne he
  have hImageK : Finset.univ.image (position K) = K :=
    Finset.image_orderEmbOfFin_univ K rfl
  have hImageI : Finset.univ.image (position I) = I :=
    Finset.image_orderEmbOfFin_univ I rfl
  apply Finset.eq_of_subset_of_card_le _ hCard.ge
  intro k hk
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hImageI.symm ▸ hk)
  have he' : position I i = position K (i.cast hCard) := by
    exact heq (i.cast hCard)
  exact hImageK ▸ Finset.mem_image.mpr ⟨i.cast hCard, Finset.mem_univ _, he'.symm⟩

/-- The decreasing pointwise sum satisfies all classical Horn inequalities,
in any dimension, directly from the two input diagram containments. -/
theorem classicalInequalities_pointwise_add {n : ℕ} {α β : Fin n → ℝ}
    (hα : Antitone α) (hβ : Antitone β) :
    ClassicalInequalities α β (α + β) := by
  intro I J K hI hJ _ _ hPos
  obtain ⟨hIK, hJK⟩ := diagrams_contained_of_coefficient_pos hPos
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  exact add_le_add (sum_selection_le_of_pi_le hI hIK hα) (sum_selection_le_of_pi_le hJ hJK hβ)

/-- For two strictly decreasing inputs, a tight Horn inequality at their
commuting pointwise sum has identical index sets and an empty index diagram. -/
theorem classical_inequality_eq_pointwise_add_only_prefix {n : ℕ} {α β : Fin n → ℝ}
    (hα : StrictAnti α) (hβ : StrictAnti β)
    (I J K : Finset (Fin n)) (hI : I.card = K.card) (hJ : J.card = K.card)
    (hPos : 0 < coefficient (pi I) (pi J) (pi K))
    (hEq : (∑ k ∈ K, (α k + β k)) = (∑ i ∈ I, α i) + ∑ j ∈ J, β j) :
    I = K ∧ J = K ∧ (pi K).card = 0 := by
  obtain ⟨hIK, hJK⟩ := diagrams_contained_of_coefficient_pos hPos
  have hA := sum_selection_le_of_pi_le hI hIK hα.antitone
  have hB := sum_selection_le_of_pi_le hJ hJK hβ.antitone
  rw [Finset.sum_add_distrib] at hEq
  have hAe : (∑ k ∈ K, α k) = ∑ i ∈ I, α i := by linarith only [hA, hB, hEq]
  have hBe : (∑ k ∈ K, β k) = ∑ j ∈ J, β j := by linarith only [hA, hB, hEq]
  have hIe := eq_sets_of_sum_selection_eq hI hIK hα hAe
  have hJe := eq_sets_of_sum_selection_eq hJ hJK hβ hBe
  refine ⟨hIe, hJe, ?_⟩
  subst I J
  by_contra! hn
  have hz : (pi K).card ≠ (pi K).card + (pi K).card := by omega
  exact hPos.ne' (coefficient_eq_zero_of_card_ne hz)

/-- A size-zero index diagram selects the initial slots. -/
theorem eq_initial_slots_of_card_pi_zero {n : ℕ} (K : Finset (Fin n))
    (hZero : (pi K).card = 0) : K = Finset.univ.filter (fun k ↦ k.val < K.card) := by
  have hEmpty : (pi K).cells = ∅ := Finset.card_eq_zero.mp hZero
  have he (i : Fin K.card) : (position K i).val = i.val := by
    have hRow := rowLen_pi K i.rev
    rw [Fin.rev_rev] at hRow
    have hVal : (pi K).rowLen i.rev.val = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hp
      have hm : (i.rev.val, 0) ∈ (pi K).cells := YoungDiagram.mem_iff_lt_rowLen.mpr hp
      simp [hEmpty] at hm
    have hCard := card_compl_filter_lt_position_add K i
    omega
  have hImage : Finset.univ.image (position K) = K := Finset.image_orderEmbOfFin_univ K rfl
  ext k
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ k)]
  constructor
  · intro hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hImage.symm ▸ hk)
    exact he i ▸ i.isLt
  · intro hk
    let i : Fin K.card := ⟨k.val, hk⟩
    have h : position K i = k := Fin.ext (he i)
    exact h ▸ position_mem K i

end QtSelection.LR.Horn
