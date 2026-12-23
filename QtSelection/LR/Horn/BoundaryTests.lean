import QtSelection.LR.Horn.Spectra.RankOneNecessity

/-!
# Horn index tests with an empty or full block

When a selected block is empty or full, its index diagram is empty.
The other two index diagrams are equal. Their chosen positions are
therefore identical after either an ambient extension or a leading block
of new chosen positions. Interlacing proves all these spectral tests.
-/

namespace QtSelection.LR.Horn

private theorem complement_eq_shift_of_pi_eq_of_card_eq
    {b r : ℕ} {J : Finset (Fin r)} {K : Finset (Fin (b + r))}
    (hPi : pi K = pi J) (hCard : K.card = b + J.card) :
    Kᶜ = Jᶜ.map (Fin.natAddEmb b) := by
  let e : Fin (b + J.card) ≃ Fin K.card := (Fin.castOrderIso hCard.symm).toEquiv
  have hFirst (i : Fin b) : position K (e (Fin.castAdd J.card i)) = Fin.castAdd r i := by
    let k := e (Fin.castAdd J.card i)
    have hK : k.val = i.val := rfl
    have hRev : J.card ≤ k.rev.val := by
      rw [Fin.val_rev, hK]
      omega
    have hRow := rowLen_pi K k.rev
    rw [hPi, rowLen_pi_eq_zero J hRev, Fin.rev_rev] at hRow
    have hCount := card_compl_filter_lt_position_add K k
    apply Fin.ext
    change (position K k).val = i.val
    omega
  have hLast (i : Fin J.card) : position K (e (Fin.natAdd b i)) = Fin.natAdd b (position J i) := by
    let k := e (Fin.natAdd b i)
    have hK : k.val = b + i.val := rfl
    have hRev : k.rev.val = i.rev.val := by
      rw [Fin.val_rev, hK, Fin.val_rev]
      omega
    have hRowK := rowLen_pi K k.rev
    have hRowJ := rowLen_pi J i.rev
    rw [hPi, hRev, Fin.rev_rev] at hRowK
    rw [Fin.rev_rev] at hRowJ
    have hCountK := card_compl_filter_lt_position_add K k
    have hCountJ := card_compl_filter_lt_position_add J i
    apply Fin.ext
    change (position K k).val = b + (position J i).val
    omega
  have hMemFront (i : Fin b) : Fin.castAdd r i ∈ K :=
    hFirst i ▸ position_mem K (e (Fin.castAdd J.card i))
  have hMemBack (j : Fin r) : Fin.natAdd b j ∈ K ↔ j ∈ J := by
    constructor
    · intro hj
      obtain ⟨k, hk⟩ := (mem_iff_exists_position K _).mp hj
      obtain ⟨l, rfl⟩ := e.surjective k
      induction l using Fin.addCases with
      | left i =>
        have heq := congrArg Fin.val (hk.symm.trans (hFirst i))
        change b + j.val = i.val at heq
        omega
      | right i =>
        have heq : j = position J i := by
          have hh := congrArg Fin.val (hk.symm.trans (hLast i))
          change b + j.val = b + (position J i).val at hh
          exact Fin.ext (Nat.add_left_cancel hh)
        exact heq.symm ▸ position_mem J i
    · intro hj
      obtain ⟨k, rfl⟩ := (mem_iff_exists_position J j).mp hj
      exact hLast k ▸ position_mem K (e (Fin.natAdd b k))
  ext k
  induction k using Fin.addCases with
  | left i =>
    refine ⟨fun h ↦ ((Finset.mem_compl.mp h) (hMemFront i)).elim, ?_⟩
    intro hi
    obtain ⟨j, _, heq⟩ := Finset.mem_map.mp hi
    have he := congrArg Fin.val heq
    change b + j.val = i.val at he
    omega
  | right j =>
    rw [Finset.mem_compl, hMemBack, ← Finset.mem_compl]
    exact (Finset.mem_map' (Fin.natAddEmb b)).symm

/-- Trace and interlacing imply the two-block test whenever the left index
set is empty or full. -/
theorem twoBlock_test_of_ressayreInterlacing_left_boundary {r₁ r₂ : ℕ}
    {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ} {γ : Fin (r₁ + r₂) → ℝ}
    (ht : TraceCondition α β γ) (hi : RessayreInterlacing α β γ)
    (I : Finset (Fin r₁)) (J : Finset (Fin r₂)) (K : Finset (Fin (r₁ + r₂)))
    (hBoundary : I = ∅ ∨ I = Finset.univ) (hCard : K.card = I.card + J.card)
    (hCoeff : 0 < coefficient (pi I) (pi J) (pi K)) :
    (∑ i ∈ I, α i) + (∑ j ∈ J, β j) ≤ ∑ k ∈ K, γ k := by
  classical
  have hPiI : pi I = ⊥ := hBoundary.elim (fun h ↦ h ▸ pi_empty) (fun h ↦ h ▸ pi_univ)
  have hPi : pi K = pi J := by
    rw [hPiI, coefficient_bot_left] at hCoeff
    split_ifs at hCoeff with he
    · exact he
    · omega
  rcases hBoundary with rfl | rfl
  · let e : Fin (r₁ + r₂) ≃o Fin (r₂ + r₁) := Fin.castOrderIso (Nat.add_comm _ _)
    let K' := K.map e.toEmbedding
    have hK' : K' = padRight J r₁ := by
      apply eq_of_pi_eq_of_card_eq
      · exact (pi_map_castOrderIso (Nat.add_comm r₁ r₂) K).trans (hPi.trans (pi_padRight J r₁).symm)
      · simpa [K'] using hCard
    let γ' := γ ∘ e.symm
    have hTransport : (∑ k ∈ K', γ' k) = ∑ k ∈ K, γ k := by
      simp [K', γ', Finset.sum_map]
    rw [Finset.sum_empty, zero_add, ← hTransport, hK', padRight, Finset.sum_map]
    apply Finset.sum_le_sum
    intro j _
    change β j ≤ γ (e.symm (Fin.castAdd r₁ j))
    exact (hi.2 j).2
  · have hK : Kᶜ = Jᶜ.map (Fin.natAddEmb r₁) :=
      complement_eq_shift_of_pi_eq_of_card_eq hPi (by simpa using hCard)
    apply (sum_compl_le_iff ht Finset.univ J K).mp
    rw [Finset.compl_univ, Finset.sum_empty, zero_add, hK, Finset.sum_map]
    exact Finset.sum_le_sum (fun j _ ↦ (hi.2 j).1)

private theorem ressayreInterlacing_cast_swap {r₁ r₂ : ℕ}
    {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ} {γ : Fin (r₁ + r₂) → ℝ}
    (h : RessayreInterlacing α β γ) :
    RessayreInterlacing β α (γ ∘ (Fin.castOrderIso (Nat.add_comm r₁ r₂)).symm) := by
  let e : Fin (r₁ + r₂) ≃o Fin (r₂ + r₁) := Fin.castOrderIso (Nat.add_comm _ _)
  constructor
  · intro j
    have hlo : e.symm (j.addNat r₁) = Fin.natAdd r₁ j := Fin.ext (by
      change j.val + r₁ = r₁ + j.val
      exact Nat.add_comm _ _)
    have hhi : e.symm (Fin.castAdd r₁ j) = Fin.castLE (Nat.le_add_left r₂ r₁) j := Fin.ext rfl
    change γ (e.symm (j.addNat r₁)) ≤ β j ∧ β j ≤ γ (e.symm (Fin.castAdd r₁ j))
    rw [hlo, hhi]
    exact h.2 j
  · intro i
    have hlo : e.symm (Fin.natAdd r₂ i) = i.addNat r₂ := Fin.ext (by
      change r₂ + i.val = i.val + r₂
      exact Nat.add_comm _ _)
    have hhi : e.symm (Fin.castLE (Nat.le_add_left r₁ r₂) i) = Fin.castAdd r₂ i := Fin.ext rfl
    change γ (e.symm (Fin.natAdd r₂ i)) ≤ α i ∧ α i ≤ γ (e.symm (Fin.castLE _ i))
    rw [hlo, hhi]
    exact h.1 i

/-- The same boundary tests hold when the right selected block is empty
or full. -/
theorem twoBlock_test_of_ressayreInterlacing_right_boundary {r₁ r₂ : ℕ}
    {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ} {γ : Fin (r₁ + r₂) → ℝ}
    (ht : TraceCondition α β γ) (hi : RessayreInterlacing α β γ)
    (I : Finset (Fin r₁)) (J : Finset (Fin r₂)) (K : Finset (Fin (r₁ + r₂)))
    (hBoundary : J = ∅ ∨ J = Finset.univ) (hCard : K.card = I.card + J.card)
    (hCoeff : 0 < coefficient (pi I) (pi J) (pi K)) :
    (∑ i ∈ I, α i) + (∑ j ∈ J, β j) ≤ ∑ k ∈ K, γ k := by
  classical
  let e : Fin (r₁ + r₂) ≃o Fin (r₂ + r₁) := Fin.castOrderIso (Nat.add_comm _ _)
  let K' := K.map e.toEmbedding
  let γ' := γ ∘ e.symm
  have hTrace' : TraceCondition β α γ' := by
    unfold TraceCondition at ht ⊢
    rw [← e.symm.toEquiv.sum_comp γ, add_comm] at ht
    exact ht
  have hPiJ : pi J = ⊥ := hBoundary.elim (fun h ↦ h ▸ pi_empty) (fun h ↦ h ▸ pi_univ)
  have hCoeff' : 0 < coefficient (pi J) (pi I) (pi K') := by
    rw [show pi K' = pi K from pi_map_castOrderIso (Nat.add_comm _ _) K, hPiJ, coefficient_bot_left]
    simpa only [hPiJ, coefficient_bot_right] using hCoeff
  have hTest := twoBlock_test_of_ressayreInterlacing_left_boundary hTrace'
    (ressayreInterlacing_cast_swap hi) J I K' hBoundary
    ((Finset.card_map _).trans (hCard.trans (Nat.add_comm _ _))) hCoeff'
  simpa [K', γ', Finset.sum_map, add_comm] using hTest

/-- After the trace and interlacing, the only spectral tests still needed
are those that select a nonempty proper subset of both input blocks. -/
theorem twoBlockInequalities_of_ressayreInterlacing_of_proper_tests {r₁ r₂ : ℕ}
    {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ} {γ : Fin (r₁ + r₂) → ℝ}
    (ht : TraceCondition α β γ) (hi : RessayreInterlacing α β γ)
    (hProper : ∀ (I : Finset (Fin r₁)) (J : Finset (Fin r₂)) (K : Finset (Fin (r₁ + r₂))),
      0 < I.card → I.card < r₁ → 0 < J.card → J.card < r₂ →
      K.card = I.card + J.card → 0 < coefficient (pi I) (pi J) (pi K) →
      (∑ i ∈ I, α i) + (∑ j ∈ J, β j) ≤ ∑ k ∈ K, γ k) :
    TwoBlockInequalities α β γ := by
  classical
  intro I J K hCard hCoeff
  by_cases hI : I = ∅ ∨ I = Finset.univ
  · exact twoBlock_test_of_ressayreInterlacing_left_boundary ht hi I J K hI hCard hCoeff
  by_cases hJ : J = ∅ ∨ J = Finset.univ
  · exact twoBlock_test_of_ressayreInterlacing_right_boundary ht hi I J K hJ hCard hCoeff
  have proper {r : ℕ} (X : Finset (Fin r)) (hn : ¬ (X = ∅ ∨ X = Finset.univ)) :
      0 < X.card ∧ X.card < r := by
    have hNonempty : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h ↦ hn (Or.inl h))
    have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr (fun h ↦ hn (Or.inr h)))
    exact ⟨Finset.card_pos.mpr hNonempty, by simpa only [Finset.card_univ, Fintype.card_fin] using hlt⟩
  exact hProper I J K (proper I hI).1 (proper I hI).2 (proper J hJ).1 (proper J hJ).2 hCard hCoeff

end QtSelection.LR.Horn
