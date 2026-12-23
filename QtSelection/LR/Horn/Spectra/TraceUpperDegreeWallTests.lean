import QtSelection.LR.Horn.Spectra.TraceUpperTestGluing
import QtSelection.LR.Horn.Spectra.TwoBlockBoundaryCrossing

/-!
# Degree wall support for an upper test family

The chamber argument applies to any necessary family of proper upper
tests that removes a realized reducing point when the degree is equal
in either orientation.
-/

noncomputable section

open Filter Set
open scoped ComplexOrder Topology

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- A necessary test family supplies an active test at every actual
reducing split in either orientation of the degree equality. -/
def TwoBlockDegreeWallTestSupport (r₁ r₂ : ℕ) (tests : Set (TraceUpperTest (r₁+r₂))) : Prop :=
  ∀ {p q : ℕ} {AL BL : Square p} {AR BR : Square q}
    (hAL : AL.IsHermitian) (hBL : BL.IsHermitian) (hAR : AR.IsHermitian) (hBR : BR.IsHermitian)
    {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ} {γ : Fin (r₁+r₂) → ℝ},
    StrictAnti α → StrictAnti β → StrictAnti γ →
    (∀ i, 0 < α i) → (∀ j, 0 < β j) → (∀ k, 0 < γ k) →
    TraceCondition α β γ → 0 < p → 0 < q →
    ∀ (eA : SortedSpectralInterleaving (padSpectrum α : Fin (r₁+r₂) → ℝ)
        (sortedSpectrum hAL) (sortedSpectrum hAR))
      (eB : SortedSpectralInterleaving (padSpectrum β : Fin (r₁+r₂) → ℝ)
        (sortedSpectrum hBL) (sortedSpectrum hBR))
      (eC : SortedSpectralInterleaving γ (sortedSpectrum (hAL.add hBL)) (sortedSpectrum (hAR.add hBR))),
    let I := unpaddedSpectralSlots eA.index (Nat.le_add_right r₁ r₂)
    let J := unpaddedSpectralSlots eB.index (Nat.le_add_left r₂ r₁)
    let K := selectedSpectralSlots eC.index
    ((pi K).card = (pi I).card + (pi J).card ∨ (pi Kᶜ).card = (pi Iᶜ).card + (pi Jᶜ).card) →
    ∃ w ∈ tests, (∑ k ∈ w.output, γ k) = w.bound α β

/-- The finite upper tests need only remove the actual degree walls to
obtain local crossings at all remaining nonlocal points. -/
theorem traceUpperWallCrossings_of_degreeWallTestSupport (p q : ℕ)
    {tests : Set (TraceUpperTest (p+(q+1)))}
    (hSupport : TwoBlockDegreeWallTestSupport p (q+1) tests) : TraceUpperWallCrossings p q tests := by
  intro α β hα hβ hα₀ hβ₀ t z hz hReal hLocal
  let γ := hornTraceChart t z
  have hStrict : StrictTraceUpperOutput tests α β γ := hz.1
  have ht : (∑ i, α i) + ∑ j, β j = t := rfl
  have hTrace : TraceCondition α β γ := ht.trans (hornTraceChart_trace t z).symm
  obtain ⟨A, B, hA, hB, hAS, hBS, hCS⟩ := hReal
  have hComm : ∃ S : tracelessHermitian (p+(q+1)), S ≠ 0 ∧ Commute S.val A ∧ Commute S.val B := by
    by_contra! hNo
    apply hLocal
    rw [← hCS]
    exact eventually_twoBlockSpectra_of_traceless_commutant hA hB hAS hBS
      (fun S hSA hSB ↦ by_contra fun hS ↦ hNo S hS hSA hSB)
  obtain ⟨S, hS, hSA, hSB⟩ := hComm
  obtain ⟨D, heA, heB, heC⟩ := exists_hermitianCommonSpectralNormalForm_of_traceless_commutant
    hA.isHermitian hB.isHermitian hS hSA hSB
  rw [hAS] at heA
  rw [hBS] at heB
  rw [hCS] at heC
  obtain ⟨eA⟩ := heA
  obtain ⟨eB⟩ := heB
  obtain ⟨eC⟩ := heC
  obtain ⟨hPos, hLt, hCard, hEq, hCases⟩ := D.padded_partialTrace_degree_or_cross
    hA.isHermitian hB.isHermitian hAS hBS hCS hα hβ hStrict.1 hα₀ hβ₀ hStrict.2.1 eA eB eC
  have hDegree (h :
      let I := unpaddedSpectralSlots eA.index (Nat.le_add_right p (q+1))
      let J := unpaddedSpectralSlots eB.index (Nat.le_add_left (q+1) p)
      let K := selectedSpectralSlots eC.index
      (pi K).card = (pi I).card + (pi J).card ∨ (pi Kᶜ).card = (pi Iᶜ).card + (pi Jᶜ).card) : False := by
    obtain ⟨w, hw, hEq'⟩ := hSupport (D.leftA_isHermitian hA.isHermitian) (D.leftB_isHermitian hB.isHermitian)
      (D.rightA_isHermitian hA.isHermitian) (D.rightB_isHermitian hB.isHermitian)
      hα hβ hStrict.1 hα₀ hβ₀ hStrict.2.1 hTrace D.p_pos D.q_pos eA eB eC h
    exact (hStrict.2.2 w hw).ne hEq'
  rcases hCases with h | h | hCross
  · exact (hDegree (Or.inl h)).elim
  · exact (hDegree (Or.inr h)).elim
  · obtain ⟨w, hwSlots, hw⟩ := exists_twoBlockTraceWall (α := α) (β := β) hPos hLt hCard
    have hActive := (hw γ hTrace).mpr hEq
    exact ⟨w, hActive, TwoBlockTraceWall.crossesLocally_of_spectrum_nhds ht hActive hwSlots rfl hCross⟩

end QtSelection.LR.Horn
