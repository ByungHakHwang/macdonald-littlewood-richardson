import QtSelection.LR.Horn.Spectra.PaddedWallGenericUniqueness
import QtSelection.LR.Horn.Spectra.SchubertEnumerationBridge

/-!
# Multiplicity one for the tests at reducing degree walls

The generic exact single-plane result on a degree wall determines the
corresponding LR coefficient once the enumerative comparison is known.
-/

noncomputable section

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {p q r₁ r₂ : ℕ}

/-- An actual complementary degree equality has coefficient one under the
generic Schubert intersection formula. -/
theorem coefficient_one_of_padded_compl_degree_of_intersectionFormula
    (hFormula : TopDegreeSchubertIntersectionFormula (r₁+r₂)) (hp : 0 < p) (hq : 0 < q)
    {AL BL : Square p} {AR BR : Square q}
    (hAL : AL.IsHermitian) (hBL : BL.IsHermitian) (hAR : AR.IsHermitian) (hBR : BR.IsHermitian)
    {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ} {γ : Fin (r₁+r₂) → ℝ}
    (hα : StrictAnti α) (hβ : StrictAnti β) (hγ : StrictAnti γ)
    (hαpos : ∀ i, 0 < α i) (hβpos : ∀ i, 0 < β i) (hγpos : ∀ k, 0 < γ k)
    (eA : SortedSpectralInterleaving (padSpectrum α : Fin (r₁+r₂) → ℝ)
      (sortedSpectrum hAL) (sortedSpectrum hAR))
    (eB : SortedSpectralInterleaving (padSpectrum β : Fin (r₁+r₂) → ℝ)
      (sortedSpectrum hBL) (sortedSpectrum hBR))
    (eC : SortedSpectralInterleaving γ (sortedSpectrum (hAL.add hBL)) (sortedSpectrum (hAR.add hBR))) :
    let I := unpaddedSpectralSlots eA.index (Nat.le_add_right r₁ r₂)
    let J := unpaddedSpectralSlots eB.index (Nat.le_add_left r₂ r₁)
    let K := selectedSpectralSlots eC.index
    (pi Kᶜ).card = (pi Iᶜ).card + (pi Jᶜ).card → coefficient (pi Iᶜ) (pi Jᶜ) (pi Kᶜ) = 1 := by
  intro I J K hD
  obtain ⟨eA', eB', hA, hB, hZeroA, hZeroB, f, hf, hF⟩ :=
    exists_principal_open_unique_matrixFlagKernel_of_padded_compl_degree hAL hBL hAR hBR
      hα hβ hγ hαpos hβpos hγpos eA eB eC hD
  have hA' := card_unpaddedSpectralSlots_eq_rank hAL eA'.index (Nat.le_add_right r₁ r₂) hαpos eA'.left_eq
  have hB' := card_unpaddedSpectralSlots_eq_rank hBL eB'.index (Nat.le_add_left r₂ r₁) hβpos eB'.left_eq
  have hRank := rank_add_eq_of_padded_split hAL hAR hBL hBR eA'.index eB'.index eC.index
    hαpos hβpos hγpos eA'.left_eq eA'.right_eq eB'.left_eq eB'.right_eq eC.left_eq eC.right_eq
  have hCard : (selectedSpectralSlots eC.index).card =
      (unpaddedSpectralSlots eA'.index (Nat.le_add_right r₁ r₂)).card +
      (unpaddedSpectralSlots eB'.index (Nat.le_add_left r₂ r₁)).card := by
    rw [card_selectedSpectralSlots, hA', hB', hRank]
  rw [← hA] at hZeroA
  rw [← hB] at hZeroB
  change (pi (selectedSpectralSlots eC.index)ᶜ).card =
    (pi (unpaddedSpectralSlots eA.index (Nat.le_add_right r₁ r₂))ᶜ).card +
    (pi (unpaddedSpectralSlots eB.index (Nat.le_add_left r₂ r₁))ᶜ).card at hD
  rw [← hA, ← hB] at hD
  have hDeg := degree_eq_of_canonicalPaddedSlots eA'.index eB'.index eC.index hZeroA hZeroB hCard hD
  obtain ⟨g, hg, hG⟩ := hFormula eA'.index eB'.index eC.index hp hq
    eA'.left_mono eB'.left_mono eC.left_mono hDeg
  obtain ⟨x, hx⟩ := (dense_eval_ne_zero (mul_ne_zero hf hg)).nonempty
  change MvPolynomial.eval x (f * g) ≠ 0 at hx
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨W, hW, hOther⟩ := hF x hx.1
  let S := splitMatrixFlagPlanes eA'.index eB'.index eC.index x
  let _ : Unique S := ⟨⟨⟨W, hW⟩⟩, fun V ↦ Subtype.ext (hOther V.val V.property)⟩
  have hCount : Nat.card S = 1 := Nat.card_unique
  have hCoeff := (hG x hx.2).symm.trans hCount
  rw [coefficient_eq_of_canonicalPaddedSlots eA'.index eB'.index eC.index hCard hZeroA hZeroB, hA, hB] at hCoeff
  exact hCoeff

end QtSelection.LR.Horn
