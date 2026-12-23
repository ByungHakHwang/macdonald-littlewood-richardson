import QtSelection.LR.Horn.Spectra.PaddedWallIncidence
import QtSelection.LR.Horn.Spectra.SpectralIncidenceTrace

/-!
# Geometric Horn indices

A triple of proper equal-cardinality index sets defines two opposite
Schubert incidence conditions and one ordinary Schubert condition. A
geometric Horn triple has a common incident plane for every triple of
inverse frames.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Proper upper Horn indices specified by universal Schubert incidence. -/
def GeometricHornIndices {n : ℕ} (I J K : Finset (Fin n)) : Prop :=
  ∃ (p q : ℕ) (eA eB eC : Fin p ⊕ Fin q ≃ Fin n),
    0 < p ∧ 0 < q ∧
    StrictMono (fun i ↦ eA (.inl i)) ∧ StrictMono (fun i ↦ eB (.inl i)) ∧
    StrictMono (fun i ↦ eC (.inl i)) ∧
    I = selectedSpectralSlots eA ∧ J = selectedSpectralSlots eB ∧ K = selectedSpectralSlots eC ∧
    ∀ T : Fin 3 → (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ),
      CoordinateFlagIncidence p (splitCoordinateFlagSteps eA eB eC)
        (splitCoordinateFlagDimensions p) T

theorem GeometricHornIndices.card_output {n : ℕ} {I J K : Finset (Fin n)}
    (h : GeometricHornIndices I J K) : 0 < K.card ∧ K.card < n := by
  obtain ⟨p, q, _, _, eC, hp, hq, _, _, _, _, _, rfl, _⟩ := h
  have hn : p + q = n := by simpa using Fintype.card_congr eC
  rw [card_selectedSpectralSlots]
  omega

/-- Geometric Horn indices give a necessary spectral inequality. -/
theorem GeometricHornIndices.spectralSum_le {n : ℕ} {I J K : Finset (Fin n)}
    (h : GeometricHornIndices I J K) {α β γ : Fin n → ℝ} (hSpec : HermitianSpectra α β γ) :
    (∑ k ∈ K, γ k) ≤ (∑ i ∈ I, α i) + ∑ j ∈ J, β j := by
  obtain ⟨_, _, eA, eB, eC, _, _, _, _, _, rfl, rfl, rfl, hInc⟩ := h
  exact spectralSum_le_of_all_splitCoordinateFlagIncidence eA eB eC hInc hSpec

private def swapInterleaving {n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ} {c : Fin n → ℝ}
    (e : SortedSpectralInterleaving c a b) : SortedSpectralInterleaving c b a where
  index := (Equiv.sumComm (Fin q) (Fin p)).trans e.index
  left_mono := e.right_mono
  right_mono := e.left_mono
  left_eq := e.right_eq
  right_eq := e.left_eq

section DegreeWall

variable {p q r₁ r₂ : ℕ}
variable {AL BL : Square p} {AR BR : Square q}
variable (hAL : AL.IsHermitian) (hBL : BL.IsHermitian) (hAR : AR.IsHermitian) (hBR : BR.IsHermitian)
variable {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ} {γ : Fin (r₁+r₂) → ℝ}
variable (hα : StrictAnti α) (hβ : StrictAnti β) (hγ : StrictAnti γ)
variable (hαpos : ∀ i, 0 < α i) (hβpos : ∀ j, 0 < β j) (hγpos : ∀ k, 0 < γ k)
variable (eA : SortedSpectralInterleaving (padSpectrum α : Fin (r₁+r₂) → ℝ)
  (sortedSpectrum hAL) (sortedSpectrum hAR))
variable (eB : SortedSpectralInterleaving (padSpectrum β : Fin (r₁+r₂) → ℝ)
  (sortedSpectrum hBL) (sortedSpectrum hBR))
variable (eC : SortedSpectralInterleaving γ (sortedSpectrum (hAL.add hBL))
  (sortedSpectrum (hAR.add hBR)))

include hα hβ hγ hαpos hβpos hγpos

private theorem exists_geometricHornIndices_of_compl_degree
    (hp : 0 < p) (hq : 0 < q)
    (hDegree : (pi (selectedSpectralSlots eC.index)ᶜ).card =
      (pi (unpaddedSpectralSlots eA.index (Nat.le_add_right r₁ r₂))ᶜ).card +
      (pi (unpaddedSpectralSlots eB.index (Nat.le_add_left r₂ r₁))ᶜ).card) :
    ∃ I J K : Finset (Fin (r₁+r₂)), GeometricHornIndices I J K ∧
      (∑ k ∈ K, γ k) = (∑ i ∈ I, padSpectrum α i) + ∑ j ∈ J, padSpectrum β j := by
  obtain ⟨eA', eB', _, _, _, _, hInc⟩ := exists_all_coordinateFlagIncidence_of_padded_compl_degree
    hAL hBL hAR hBR hα hβ hγ hαpos hβpos hγpos eA eB eC hDegree
  refine ⟨selectedSpectralSlots eA'.index, selectedSpectralSlots eB'.index,
    selectedSpectralSlots eC.index, ⟨p, q, eA'.index, eB'.index, eC.index, hp, hq, eA'.left_mono,
      eB'.left_mono, eC.left_mono, rfl, rfl, rfl, hInc⟩, ?_⟩
  change (∑ k ∈ eC.leftSlots, γ k) =
    (∑ i ∈ eA'.leftSlots, padSpectrum α i) + ∑ j ∈ eB'.leftSlots, padSpectrum β j
  rw [eC.sum_leftSlots, eA'.sum_leftSlots, eB'.sum_leftSlots,
    ← trace_re_eq_sum_sortedSpectrum, ← trace_re_eq_sum_sortedSpectrum,
    ← trace_re_eq_sum_sortedSpectrum, Matrix.trace_add, Complex.add_re]

/-- Either orientation of a padded degree equality gives an active
geometric Horn inequality. -/
theorem exists_geometricHornIndices_eq_of_padded_degree
    (hp : 0 < p) (hq : 0 < q)
    (hDegree :
      let I := unpaddedSpectralSlots eA.index (Nat.le_add_right r₁ r₂)
      let J := unpaddedSpectralSlots eB.index (Nat.le_add_left r₂ r₁)
      let K := selectedSpectralSlots eC.index
      (pi K).card = (pi I).card + (pi J).card ∨ (pi Kᶜ).card = (pi Iᶜ).card + (pi Jᶜ).card) :
    ∃ I J K : Finset (Fin (r₁+r₂)), GeometricHornIndices I J K ∧
      (∑ k ∈ K, γ k) = (∑ i ∈ I, padSpectrum α i) + ∑ j ∈ J, padSpectrum β j := by
  rcases hDegree with h | h
  · apply exists_geometricHornIndices_of_compl_degree hAR hBR hAL hBL
      hα hβ hγ hαpos hβpos hγpos (swapInterleaving eA) (swapInterleaving eB) (swapInterleaving eC) hq hp
    change (pi (selectedSpectralSlots ((Equiv.sumComm _ _).trans eC.index))ᶜ).card =
      (pi (unpaddedSpectralSlots ((Equiv.sumComm _ _).trans eA.index) _)ᶜ).card +
      (pi (unpaddedSpectralSlots ((Equiv.sumComm _ _).trans eB.index) _)ᶜ).card
    simpa only [selectedSpectralSlots_sumComm, unpaddedSpectralSlots_sumComm, compl_compl] using h
  · exact exists_geometricHornIndices_of_compl_degree hAL hBL hAR hBR
      hα hβ hγ hαpos hβpos hγpos eA eB eC hp hq h

end DegreeWall

end QtSelection.LR.Horn
