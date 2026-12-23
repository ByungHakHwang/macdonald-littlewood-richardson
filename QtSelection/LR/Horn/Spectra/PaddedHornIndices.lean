import QtSelection.LR.Horn.Spectra.PaddedSpectralIndices

/-!
# Canonical padded Horn index sets

A chosen positive index set followed by the first chosen zero slots is
the index set obtained by appending a chosen block and padding on the right.
-/

noncomputable section

namespace QtSelection.LR.Horn

private theorem mem_map_padRight_appendChosen {g block unused n : ℕ}
    (hlen : g + block + unused = n) (I : Finset (Fin g)) (k : Fin n) :
    k ∈ (padRight (appendChosen I block) unused).map (Fin.castOrderIso hlen).toEmbedding ↔
      (∃ i ∈ I, i.val = k.val) ∨ (g ≤ k.val ∧ k.val < g+block) := by
  constructor
  · intro hk
    obtain ⟨x, hx, hxk⟩ := Finset.mem_map.mp hk
    obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hx
    have hyk : y.val = k.val := (congrArg Fin.val hyx).trans (congrArg Fin.val hxk)
    rcases Finset.mem_union.mp hy with h | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp h
      exact Or.inl ⟨i, hi, hyk⟩
    · right
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp h
      change g+j.val = k.val at hyk
      have := j.isLt
      omega
  · rintro (⟨i, hi, hik⟩ | ⟨hk₀, hk₁⟩)
    · refine Finset.mem_map.mpr ⟨Fin.castAdd unused (Fin.castAdd block i), ?_, Fin.ext hik⟩
      exact Finset.mem_map.mpr ⟨_, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩), rfl⟩
    · let j : Fin block := ⟨k.val-g, by omega⟩
      have hjk : g+j.val = k.val := by dsimp [j]; omega
      refine Finset.mem_map.mpr ⟨Fin.castAdd unused (Fin.natAdd g j), ?_, Fin.ext hjk⟩
      exact Finset.mem_map.mpr ⟨_, Finset.mem_union_right _ (Finset.mem_map.mpr
        ⟨j, Finset.mem_univ _, rfl⟩), rfl⟩

/-- Reading the unpadded slots and the first zero slots determines the
full selected index set in the standard block-padding notation. -/
theorem selectedSpectralSlots_eq_canonicalPadding {n g p q block unused : ℕ}
    (hlen : g + block + unused = n) (hg : g ≤ n) (e : Fin p ⊕ Fin q ≃ Fin n)
    (hZero : ∀ k : Fin n, g ≤ k.val → (k ∈ selectedSpectralSlots e ↔ k.val < g+block)) :
    selectedSpectralSlots e =
      (padRight (appendChosen (unpaddedSpectralSlots e hg) block) unused).map
        (Fin.castOrderIso hlen).toEmbedding := by
  ext k
  rw [mem_map_padRight_appendChosen]
  by_cases hk : k.val < g
  · constructor
    · intro hi
      refine Or.inl ⟨⟨k.val, hk⟩, (mem_unpaddedSpectralSlots e hg _).mpr ?_, rfl⟩
      exact (mem_selectedSpectralSlots e _).mp hi
    · rintro (⟨i, hi, hik⟩ | ⟨h, _⟩)
      · have he : Fin.castLEEmb hg i = k := Fin.ext hik
        rw [← he]
        exact (mem_selectedSpectralSlots e _).mpr ((mem_unpaddedSpectralSlots e hg i).mp hi)
      · omega
  · rw [hZero k (Nat.le_of_not_gt hk)]
    constructor
    · exact fun h ↦ Or.inr ⟨Nat.le_of_not_gt hk, h⟩
    · rintro (⟨i, _, hi⟩ | ⟨_, h⟩)
      · have := i.isLt
        omega
      · exact h

/-- Positive lengths and an additive cardinality identify the padded test
coefficient with the complementary unpadded two-block coefficient. -/
theorem coefficient_eq_of_canonicalPaddedSlots {r₁ r₂ p q : ℕ}
    (eA eB eC : Fin p ⊕ Fin q ≃ Fin (r₁+r₂))
    (hCard :
      (selectedSpectralSlots eC).card = (unpaddedSpectralSlots eA (Nat.le_add_right r₁ r₂)).card +
        (unpaddedSpectralSlots eB (Nat.le_add_left r₂ r₁)).card)
    (hZeroA : ∀ k : Fin (r₁+r₂), r₁ ≤ k.val → (k ∈ selectedSpectralSlots eA ↔
      k.val < r₁ + (p - (unpaddedSpectralSlots eA (Nat.le_add_right r₁ r₂)).card)))
    (hZeroB : ∀ k : Fin (r₁+r₂), r₂ ≤ k.val → (k ∈ selectedSpectralSlots eB ↔
      k.val < r₂ + (p - (unpaddedSpectralSlots eB (Nat.le_add_left r₂ r₁)).card))) :
    coefficient (pi (selectedSpectralSlots eA)) (pi (selectedSpectralSlots eB))
        (pi (selectedSpectralSlots eC)) =
      coefficient (pi (unpaddedSpectralSlots eA (Nat.le_add_right r₁ r₂))ᶜ)
        (pi (unpaddedSpectralSlots eB (Nat.le_add_left r₂ r₁))ᶜ) (pi (selectedSpectralSlots eC)ᶜ) := by
  let I := unpaddedSpectralSlots eA (Nat.le_add_right r₁ r₂)
  let J := unpaddedSpectralSlots eB (Nat.le_add_left r₂ r₁)
  let K := selectedSpectralSlots eC
  have h₀ : p = I.card + J.card := (card_selectedSpectralSlots eC).symm.trans hCard
  have hI : I.card ≤ r₁ := by simpa using I.card_le_univ
  have hJ : J.card ≤ r₂ := by simpa using J.card_le_univ
  have hA : r₁ + J.card + (r₂-J.card) = r₁+r₂ := by omega
  have hB : r₂ + I.card + (r₁-I.card) = r₁+r₂ := by omega
  have hJA : p - I.card = J.card := by omega
  have hIB : p - J.card = I.card := by omega
  have hU := selectedSpectralSlots_eq_canonicalPadding hA (Nat.le_add_right r₁ r₂) eA
    (by
      intro k hk
      have h := hZeroA k hk
      change k ∈ _ ↔ k.val < r₁ + (p-I.card) at h
      rwa [hJA] at h)
  have hV := selectedSpectralSlots_eq_canonicalPadding hB (Nat.le_add_left r₂ r₁) eB
    (by
      intro k hk
      have h := hZeroB k hk
      change k ∈ _ ↔ k.val < r₂ + (p-J.card) at h
      rwa [hIB] at h)
  have hC : Kᶜ.card = Iᶜ.card + Jᶜ.card := by
    change K.card = I.card + J.card at hCard
    simp only [Finset.card_compl, Fintype.card_fin]
    omega
  rw [hU, hV, pi_map_castOrderIso, pi_map_castOrderIso]
  have h := coefficient_twoBlockComplements Iᶜ Jᶜ Kᶜ hC
  have hD : r₂ - Jᶜ.card = J.card := by simp only [Finset.card_compl, Fintype.card_fin]; omega
  have hE : r₁ - Iᶜ.card = I.card := by simp only [Finset.card_compl, Fintype.card_fin]; omega
  rw [hD, hE] at h
  simpa only [compl_compl, pi_padRight] using h

end QtSelection.LR.Horn
