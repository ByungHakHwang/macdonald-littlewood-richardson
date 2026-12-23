import QtSelection.LR.Horn.Spectra.PaddedWallIncidence
import QtSelection.LR.Horn.Spectra.SchubertSplitGenericUniqueness

/-!
# The generic intersection count on a padded degree wall

Complementary degree equality produces canonically padded Schubert
indices whose three flags have exactly one common plane on a nonempty
principal open of the affine space of frame matrices.
-/

noncomputable section

open MvPolynomial

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {p q r₁ r₂ : ℕ}

/-- The canonically padded indices of an actual degree wall have one
incident plane for generic triples of inverse-frame matrices. -/
theorem exists_principal_open_unique_matrixFlagKernel_of_padded_compl_degree
    {AL BL : Square p} {AR BR : Square q}
    (hAL : AL.IsHermitian) (hBL : BL.IsHermitian) (hAR : AR.IsHermitian) (hBR : BR.IsHermitian)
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
      ∃ f : MvPolynomial (Fin 3 × Fin (r₁+r₂) × Fin (r₁+r₂)) ℂ, f ≠ 0 ∧ ∀ x, eval x f ≠ 0 →
        ∃! W : Submodule ℂ (Fin (r₁+r₂) → ℂ), Module.finrank ℂ W = p ∧
          ∀ j i, splitCoordinateFlagDimensions p j i ≤ Module.finrank ℂ
            ↥(W ⊓ matrixFlagKernel (splitCoordinateFlagSteps eA'.index eB'.index eC.index j i)
              (schubertFrameMatrix x j)) := by
  obtain ⟨A', B', hA, hB, hZeroA, hZeroB, hTieA, hTieB, hDim⟩ :=
    exists_canonical_padded_interleavings_of_compl_degree hAL hBL hAR hBR hα hβ hγ
      hαpos hβpos hγpos eA eB eC hDegree
  have hα' := padSpectrum_antitone (n := r₁+r₂) α hα.antitone (fun i ↦ (hαpos i).le)
  have hβ' := padSpectrum_antitone (n := r₁+r₂) β hβ.antitone (fun i ↦ (hβpos i).le)
  exact ⟨A', B', hA, hB, hZeroA, hZeroB,
    exists_principal_open_unique_matrixFlagKernel_of_inertia_eq hAL hBL hAR hBR hα' hβ' hγ
      A' B' eC hTieA hTieB hDim⟩

end QtSelection.LR.Horn
