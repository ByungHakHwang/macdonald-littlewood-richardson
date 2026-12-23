import QtSelection.LR.Horn.Spectra.PaddedHornIndices

/-!
# Degree comparison for canonical padded Horn indices

Appending chosen slots adds full rows to the index diagram. When the
selected ranks add, the two extra rectangles yield the degree relation
for the opposite Schubert conditions on padded input lists.
-/

noncomputable section

namespace QtSelection.LR.Horn

/-- Each appended chosen slot adds a full row of available width. -/
theorem card_pi_appendChosen {g : ℕ} (I : Finset (Fin g)) (block : ℕ) :
    (pi (appendChosen I block)).card = (pi I).card + block * Iᶜ.card := by
  rw [YoungDiagram.card_eq_sum_range_rowLen _ ((pi_colLen_zero_le _).trans_eq
    ((card_appendChosen I block).trans (Nat.add_comm _ _))), Finset.sum_range_add,
    YoungDiagram.card_eq_sum_range_rowLen _ (pi_colLen_zero_le I)]
  have hWidth : g-I.card = Iᶜ.card := by simp only [Finset.card_compl, Fintype.card_fin]
  rw [Finset.sum_congr rfl (fun i hi ↦ (rowLen_pi_appendChosen_front I (Finset.mem_range.mp hi)).trans
    hWidth), Finset.sum_congr rfl (fun i _ ↦ rowLen_pi_appendChosen_tail I block i)]
  simp [add_comm]

private theorem card_pi_canonicalPaddedSlots {n g p q block unused : ℕ}
    (hlen : g + block + unused = n) (hg : g ≤ n) (e : Fin p ⊕ Fin q ≃ Fin n)
    (hZero : ∀ k : Fin n, g ≤ k.val → (k ∈ selectedSpectralSlots e ↔ k.val < g+block)) :
    let I := unpaddedSpectralSlots e hg
    (pi (selectedSpectralSlots e)).card = (pi I).card + block * Iᶜ.card := by
  dsimp only
  rw [selectedSpectralSlots_eq_canonicalPadding hlen hg e hZero, pi_map_castOrderIso,
    pi_padRight, card_pi_appendChosen]

/-- Complementary degree equality on the positive slots gives upper
degree equality for the full canonically padded index sets. -/
theorem degree_eq_of_canonicalPaddedSlots {r₁ r₂ p q : ℕ}
    (eA eB eC : Fin p ⊕ Fin q ≃ Fin (r₁+r₂))
    (hZeroA : ∀ k : Fin (r₁+r₂), r₁ ≤ k.val → (k ∈ selectedSpectralSlots eA ↔
      k.val < r₁ + (p - (unpaddedSpectralSlots eA (Nat.le_add_right r₁ r₂)).card)))
    (hZeroB : ∀ k : Fin (r₁+r₂), r₂ ≤ k.val → (k ∈ selectedSpectralSlots eB ↔
      k.val < r₂ + (p - (unpaddedSpectralSlots eB (Nat.le_add_left r₂ r₁)).card)))
    (hCard : (selectedSpectralSlots eC).card =
      (unpaddedSpectralSlots eA (Nat.le_add_right r₁ r₂)).card +
        (unpaddedSpectralSlots eB (Nat.le_add_left r₂ r₁)).card)
    (hDegree : (pi (selectedSpectralSlots eC)ᶜ).card =
      (pi (unpaddedSpectralSlots eA (Nat.le_add_right r₁ r₂))ᶜ).card +
        (pi (unpaddedSpectralSlots eB (Nat.le_add_left r₂ r₁))ᶜ).card) :
    (pi (selectedSpectralSlots eC)).card =
      (pi (selectedSpectralSlots eA)).card + (pi (selectedSpectralSlots eB)).card := by
  let I := unpaddedSpectralSlots eA (Nat.le_add_right r₁ r₂)
  let J := unpaddedSpectralSlots eB (Nat.le_add_left r₂ r₁)
  let K := selectedSpectralSlots eC
  have hp : p = I.card + J.card := (card_selectedSpectralSlots eC).symm.trans hCard
  have hI : I.card ≤ r₁ := by simpa using I.card_le_univ
  have hJ : J.card ≤ r₂ := by simpa using J.card_le_univ
  have hA : r₁ + J.card + (r₂-J.card) = r₁+r₂ := by omega
  have hB : r₂ + I.card + (r₁-I.card) = r₁+r₂ := by omega
  have hJA : p-I.card = J.card := by omega
  have hIB : p-J.card = I.card := by omega
  have hU := card_pi_canonicalPaddedSlots hA (Nat.le_add_right r₁ r₂) eA (by
    intro k hk
    have h := hZeroA k hk
    change k ∈ _ ↔ k.val < r₁ + (p-I.card) at h
    rwa [hJA] at h)
  have hV := card_pi_canonicalPaddedSlots hB (Nat.le_add_left r₂ r₁) eB (by
    intro k hk
    have h := hZeroB k hk
    change k ∈ _ ↔ k.val < r₂ + (p-J.card) at h
    rwa [hIB] at h)
  change (pi (selectedSpectralSlots eA)).card = (pi I).card + J.card * Iᶜ.card at hU
  change (pi (selectedSpectralSlots eB)).card = (pi J).card + I.card * Jᶜ.card at hV
  have hn : p+q = r₁+r₂ := by simpa using Fintype.card_congr eC
  have hq : q = Iᶜ.card + Jᶜ.card := by
    simp only [Finset.card_compl, Fintype.card_fin]
    omega
  have hRect : I.card * Iᶜ.card + J.card * Jᶜ.card + (J.card * Iᶜ.card + I.card * Jᶜ.card) = p*q := by
    rw [hp, hq]
    ring
  have hIDeg := card_pi_add_compl I
  have hJDeg := card_pi_add_compl J
  have hKDeg := card_pi_selected_add_compl eC
  change (pi Kᶜ).card = (pi Iᶜ).card + (pi Jᶜ).card at hDegree
  change (pi K).card + (pi Kᶜ).card = p*q at hKDeg
  rw [hU, hV]
  change (pi K).card = _
  omega

end QtSelection.LR.Horn
