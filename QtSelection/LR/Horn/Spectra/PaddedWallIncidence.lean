import QtSelection.LR.Horn.Spectra.PaddedSpectralIndices
import QtSelection.LR.Horn.Spectra.SpectralGlobalIncidence

/-!
# The Schubert incidence on a padded degree wall

On the orientation whose complementary degrees add, the negative
Sylvester inertia counts add. Choosing the first zero slots identifies
the resulting transverse intersection with the padded upper Horn flags.
-/

noncomputable section

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {p q r₁ r₂ : ℕ}

/-- Complementary degree equality determines canonically ordered padded
slots, with left-first ties and equality of the negative inertia counts. -/
theorem exists_canonical_padded_interleavings_of_compl_degree
    {AL BL : Square p} {AR BR : Square q}
    (hAL : AL.IsHermitian) (hBL : BL.IsHermitian)
    (hAR : AR.IsHermitian) (hBR : BR.IsHermitian)
    {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ} {γ : Fin (r₁+r₂) → ℝ}
    (hα : StrictAnti α) (hβ : StrictAnti β) (hγ : StrictAnti γ)
    (hαpos : ∀ i, 0 < α i) (hβpos : ∀ j, 0 < β j) (hγpos : ∀ k, 0 < γ k)
    (eA : SortedSpectralInterleaving (padSpectrum α : Fin (r₁+r₂) → ℝ)
      (sortedSpectrum hAL) (sortedSpectrum hAR))
    (eB : SortedSpectralInterleaving (padSpectrum β : Fin (r₁+r₂) → ℝ)
      (sortedSpectrum hBL) (sortedSpectrum hBR))
    (eC : SortedSpectralInterleaving γ (sortedSpectrum (hAL.add hBL)) (sortedSpectrum (hAR.add hBR)))
    (hDegree : (pi (selectedSpectralSlots eC.index)ᶜ).card =
      (pi (unpaddedSpectralSlots eA.index (Nat.le_add_right r₁ r₂))ᶜ).card +
      (pi (unpaddedSpectralSlots eB.index (Nat.le_add_left r₂ r₁))ᶜ).card) :
    ∃ (eA' : SortedSpectralInterleaving (padSpectrum α : Fin (r₁+r₂) → ℝ)
        (sortedSpectrum hAL) (sortedSpectrum hAR))
      (eB' : SortedSpectralInterleaving (padSpectrum β : Fin (r₁+r₂) → ℝ)
        (sortedSpectrum hBL) (sortedSpectrum hBR)),
      unpaddedSpectralSlots eA'.index (Nat.le_add_right r₁ r₂) =
        unpaddedSpectralSlots eA.index (Nat.le_add_right r₁ r₂) ∧
      unpaddedSpectralSlots eB'.index (Nat.le_add_left r₂ r₁) =
        unpaddedSpectralSlots eB.index (Nat.le_add_left r₂ r₁) ∧
      (∀ k : Fin (r₁+r₂), r₁ ≤ k.val →
        (k ∈ selectedSpectralSlots eA'.index ↔
          k.val < r₁ + (p - (unpaddedSpectralSlots eA.index (Nat.le_add_right r₁ r₂)).card))) ∧
      (∀ k : Fin (r₁+r₂), r₂ ≤ k.val →
        (k ∈ selectedSpectralSlots eB'.index ↔
          k.val < r₂ + (p - (unpaddedSpectralSlots eB.index (Nat.le_add_left r₂ r₁)).card))) ∧
      (∀ i j, sortedSpectrum hAL i = sortedSpectrum hAR j → eA'.index (.inl i) < eA'.index (.inr j)) ∧
      (∀ i j, sortedSpectrum hBL i = sortedSpectrum hBR j → eB'.index (.inl i) < eB'.index (.inr j)) ∧
      inertiaCount (-1) (sylvesterDifference_isHermitian hAL hAR) +
        inertiaCount (-1) (sylvesterDifference_isHermitian hBL hBR) =
        inertiaCount (-1) (sylvesterDifference_isHermitian (hAL.add hBL) (hAR.add hBR)) := by
  have hRank := rank_add_eq_of_padded_split hAL hAR hBL hBR eA.index eB.index eC.index
    hαpos hβpos hγpos eA.left_eq eA.right_eq eB.left_eq eB.right_eq eC.left_eq eC.right_eq
  obtain ⟨hInvert, _, hNeg⟩ := inertiaCount_schurComplement_add_eq_padded_degrees
    hAL hAR hBL hBR eA.index eB.index eC.index hα hβ hγ hαpos hβpos
    eA.left_eq eA.right_eq eB.left_eq eB.right_eq eC.left_eq eC.right_eq hRank
  let hL := sylvesterDifference_isHermitian hAL hAR
  let hM := sylvesterDifference_isHermitian hBL hBR
  let hC := sylvesterDifference_isHermitian (hAL.add hBL) (hAR.add hBR)
  let hQ := isHermitian_shifted_schurComplement hL hM
  change _ + _ + inertiaCount (-1) hQ = _ at hNeg
  have hZero : inertiaCount (-1) hQ = 0 := by omega
  have hInd := inertiaCount_schurComplement_add (-1) hL hM hInvert
  have hC' := inertiaCount_congr_matrix (-1) (sylvesterDifference_add AL BL AR BR) hC (hL.add hM)
  change inertiaCount (-1) (hL.add hM) + inertiaCount (-1) hQ =
    inertiaCount (-1) hL + inertiaCount (-1) hM at hInd
  rw [← hC', hZero, add_zero] at hInd
  have hα' := padSpectrum_antitone (n := r₁+r₂) α hα.antitone (fun i ↦ (hαpos i).le)
  have hβ' := padSpectrum_antitone (n := r₁+r₂) β hβ.antitone (fun i ↦ (hβpos i).le)
  obtain ⟨A', hTieA⟩ := eA.exists_left_before_right_ties hα'
    (sortedSpectrum_antitone hAL) (sortedSpectrum_antitone hAR)
  obtain ⟨B', hTieB⟩ := eB.exists_left_before_right_ties hβ'
    (sortedSpectrum_antitone hBL) (sortedSpectrum_antitone hBR)
  have hA := unpaddedSpectralSlots_eq_of_interleavings (Nat.le_add_right r₁ r₂) hα hαpos A' eA
  have hB := unpaddedSpectralSlots_eq_of_interleavings (Nat.le_add_left r₂ r₁) hβ hβpos B' eB
  refine ⟨A', B', hA, hB, ?_, ?_, hTieA, hTieB, hInd.symm⟩
  · intro k hk
    rw [← hA]
    exact mem_selectedSpectralSlots_leftFirst_of_ge (Nat.le_add_right r₁ r₂) A' hTieA hk
  · intro k hk
    rw [← hB]
    exact mem_selectedSpectralSlots_leftFirst_of_ge (Nat.le_add_left r₂ r₁) B' hTieB hk

/-- An actual split at complementary degree equality has a common plane
for every triple of flags with the canonically padded upper indices. -/
theorem exists_all_coordinateFlagIncidence_of_padded_compl_degree
    {AL BL : Square p} {AR BR : Square q}
    (hAL : AL.IsHermitian) (hBL : BL.IsHermitian)
    (hAR : AR.IsHermitian) (hBR : BR.IsHermitian)
    {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ} {γ : Fin (r₁+r₂) → ℝ}
    (hα : StrictAnti α) (hβ : StrictAnti β) (hγ : StrictAnti γ)
    (hαpos : ∀ i, 0 < α i) (hβpos : ∀ j, 0 < β j) (hγpos : ∀ k, 0 < γ k)
    (eA : SortedSpectralInterleaving (padSpectrum α : Fin (r₁+r₂) → ℝ)
      (sortedSpectrum hAL) (sortedSpectrum hAR))
    (eB : SortedSpectralInterleaving (padSpectrum β : Fin (r₁+r₂) → ℝ)
      (sortedSpectrum hBL) (sortedSpectrum hBR))
    (eC : SortedSpectralInterleaving γ (sortedSpectrum (hAL.add hBL)) (sortedSpectrum (hAR.add hBR)))
    (hDegree : (pi (selectedSpectralSlots eC.index)ᶜ).card =
      (pi (unpaddedSpectralSlots eA.index (Nat.le_add_right r₁ r₂))ᶜ).card +
      (pi (unpaddedSpectralSlots eB.index (Nat.le_add_left r₂ r₁))ᶜ).card) :
    ∃ (eA' : SortedSpectralInterleaving (padSpectrum α : Fin (r₁+r₂) → ℝ)
        (sortedSpectrum hAL) (sortedSpectrum hAR))
      (eB' : SortedSpectralInterleaving (padSpectrum β : Fin (r₁+r₂) → ℝ)
        (sortedSpectrum hBL) (sortedSpectrum hBR)),
      unpaddedSpectralSlots eA'.index (Nat.le_add_right r₁ r₂) =
        unpaddedSpectralSlots eA.index (Nat.le_add_right r₁ r₂) ∧
      unpaddedSpectralSlots eB'.index (Nat.le_add_left r₂ r₁) =
        unpaddedSpectralSlots eB.index (Nat.le_add_left r₂ r₁) ∧
      (∀ k : Fin (r₁+r₂), r₁ ≤ k.val →
        (k ∈ selectedSpectralSlots eA'.index ↔
          k.val < r₁ + (p - (unpaddedSpectralSlots eA.index (Nat.le_add_right r₁ r₂)).card))) ∧
      (∀ k : Fin (r₁+r₂), r₂ ≤ k.val →
        (k ∈ selectedSpectralSlots eB'.index ↔
          k.val < r₂ + (p - (unpaddedSpectralSlots eB.index (Nat.le_add_left r₂ r₁)).card))) ∧
      ∀ T : Fin 3 → (Fin (r₁+r₂) → ℂ) →ₗ[ℂ] (Fin (r₁+r₂) → ℂ),
        CoordinateFlagIncidence p (splitCoordinateFlagSteps eA'.index eB'.index eC.index)
          (splitCoordinateFlagDimensions p) T := by
  obtain ⟨A', B', hA, hB, hZeroA, hZeroB, hTieA, hTieB, hDim⟩ :=
    exists_canonical_padded_interleavings_of_compl_degree hAL hBL hAR hBR hα hβ hγ
      hαpos hβpos hγpos eA eB eC hDegree
  have hα' := padSpectrum_antitone (n := r₁+r₂) α hα.antitone (fun i ↦ (hαpos i).le)
  have hβ' := padSpectrum_antitone (n := r₁+r₂) β hβ.antitone (fun i ↦ (hβpos i).le)
  exact ⟨A', B', hA, hB, hZeroA, hZeroB, coordinateFlagIncidence_of_inertia_eq hAL hBL hAR hBR
    hα' hβ' hγ A' B' eC hTieA hTieB hDim⟩

end QtSelection.LR.Horn
