import QtSelection.LR.Horn.Spectra.TwoBlockBoundaryCrossing

/-!
# Partial-trace crossings for signed Hermitian spectra

A common reducing split at simple input and output spectra either has a
Horn degree equality in one orientation or its partial trace crosses
both sides through nearby Hermitian realizations.
-/

open scoped Topology
open Filter

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- A simple reducing split has an actual selected or complementary
degree wall, or nearby realizations on both sides of its partial trace. -/
theorem HermitianCommonSplit.classical_partialTrace_degree_or_cross
    {n : ℕ} {A B : Square n} (D : HermitianCommonSplit A B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) {α β γ : Fin n → ℝ}
    (hαSpec : sortedSpectrum hA = α) (hβSpec : sortedSpectrum hB = β)
    (hγSpec : sortedSpectrum (hA.add hB) = γ)
    (hα : StrictAnti α) (hβ : StrictAnti β) (hγ : StrictAnti γ)
    (eA : SortedSpectralInterleaving α
      (sortedSpectrum (D.leftA_isHermitian hA)) (sortedSpectrum (D.rightA_isHermitian hA)))
    (eB : SortedSpectralInterleaving β
      (sortedSpectrum (D.leftB_isHermitian hB)) (sortedSpectrum (D.rightB_isHermitian hB)))
    (eC : SortedSpectralInterleaving γ
      (sortedSpectrum ((D.leftA_isHermitian hA).add (D.leftB_isHermitian hB)))
      (sortedSpectrum ((D.rightA_isHermitian hA).add (D.rightB_isHermitian hB)))) :
    let I := selectedSpectralSlots eA.index
    let J := selectedSpectralSlots eB.index
    let K := selectedSpectralSlots eC.index
    0 < K.card ∧ K.card < n ∧ I.card = K.card ∧ J.card = K.card ∧
      (∑ k ∈ K, γ k) = (∑ i ∈ I, α i) + ∑ j ∈ J, β j ∧
      ((pi K).card = (pi I).card + (pi J).card ∨
        (pi Kᶜ).card = (pi Iᶜ).card + (pi Jᶜ).card ∨
        ∀ V ∈ 𝓝 γ,
          (∃ δ ∈ V, (∑ k ∈ K, γ k) < (∑ k ∈ K, δ k) ∧ HermitianSpectra α β δ) ∧
          (∃ δ ∈ V, (∑ k ∈ K, δ k) < (∑ k ∈ K, γ k) ∧ HermitianSpectra α β δ)) := by
  let hAL := D.leftA_isHermitian hA
  let hAR := D.rightA_isHermitian hA
  let hBL := D.leftB_isHermitian hB
  let hBR := D.rightB_isHermitian hB
  dsimp only
  refine ⟨by simpa only [card_selectedSpectralSlots] using D.p_pos, ?_, by simp, by simp, ?_, ?_⟩
  · rw [card_selectedSpectralSlots]
    exact lt_of_lt_of_eq (Nat.lt_add_of_pos_right D.q_pos) D.dimension
  · change (∑ k ∈ eC.leftSlots, γ k) = (∑ i ∈ eA.leftSlots, α i) + ∑ j ∈ eB.leftSlots, β j
    rw [eC.sum_leftSlots, eA.sum_leftSlots, eB.sum_leftSlots, ← trace_re_eq_sum_sortedSpectrum,
      ← trace_re_eq_sum_sortedSpectrum, ← trace_re_eq_sum_sortedSpectrum, Matrix.trace_add, Complex.add_re]
  · by_cases hOpp : HasOppositeSchurUnitColumns
        (sylvesterDifference D.leftA D.rightA) (sylvesterDifference D.leftB D.rightB)
    · obtain ⟨hN, _, _⟩ := inertiaCount_schurComplement_add_eq_degrees hAL hAR hBL hBR
        eA.index eB.index eC.index hα hβ hγ
        eA.left_eq eA.right_eq eB.left_eq eB.right_eq eC.left_eq eC.right_eq
      rw [← sylvesterDifference_add] at hN
      exact Or.inr (Or.inr (D.cross_of_opposite_schur_signs hA hB eC.index hγ hαSpec hβSpec hγSpec
        eC.left_eq eC.right_eq hN hOpp))
    · rcases horn_degree_or_compl_of_no_opposite_schur_unit_columns hAL hAR hBL hBR
          eA.index eB.index eC.index hα hβ hγ
          eA.left_eq eA.right_eq eB.left_eq eB.right_eq eC.left_eq eC.right_eq hOpp with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

end QtSelection.LR.Horn
