import QtSelection.LR.Horn.Criterion
import QtSelection.LR.Horn.Spectra.TwoBlockBoundaryCrossing
import QtSelection.LR.Horn.Spectra.TwoBlockWallCriterion

/-!
# The two-block criterion from support of reducing degree walls

At a nonlocal realized point, a common reducing split gives an additive
partial trace. If its degree agrees with a Horn test of positive LR
coefficient, strictness excludes the point. The crossing alternative
therefore gives the local deformation needed for the chamber argument.
-/

noncomputable section

open Filter Set
open scoped ComplexOrder Topology

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- An actual common reducing split of positive simple two-block spectra
provides a positive LR coefficient in each orientation of degree equality. -/
def TwoBlockReducingDegreeWallSupport (r₁ r₂ : ℕ) : Prop :=
  ∀ {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ} {γ : Fin (r₁ + r₂) → ℝ}
    {A B : Square (r₁ + r₂)} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (D : HermitianCommonSplit A B),
    StrictAnti α → StrictAnti β → StrictAnti γ →
    (∀ i, 0 < α i) → (∀ j, 0 < β j) → (∀ k, 0 < γ k) →
    sortedSpectrum hA.isHermitian = padSpectrum α →
    sortedSpectrum hB.isHermitian = padSpectrum β →
    sortedSpectrum (hA.isHermitian.add hB.isHermitian) = γ →
    ∀ (eA : SortedSpectralInterleaving (padSpectrum α)
        (sortedSpectrum (D.leftA_isHermitian hA.isHermitian))
        (sortedSpectrum (D.rightA_isHermitian hA.isHermitian)))
      (eB : SortedSpectralInterleaving (padSpectrum β)
        (sortedSpectrum (D.leftB_isHermitian hB.isHermitian))
        (sortedSpectrum (D.rightB_isHermitian hB.isHermitian)))
      (eC : SortedSpectralInterleaving γ
        (sortedSpectrum ((D.leftA_isHermitian hA.isHermitian).add (D.leftB_isHermitian hB.isHermitian)))
        (sortedSpectrum ((D.rightA_isHermitian hA.isHermitian).add (D.rightB_isHermitian hB.isHermitian)))),
    let I := unpaddedSpectralSlots eA.index (Nat.le_add_right r₁ r₂)
    let J := unpaddedSpectralSlots eB.index (Nat.le_add_left r₂ r₁)
    let K := selectedSpectralSlots eC.index
    ((pi K).card = (pi I).card + (pi J).card → 0 < coefficient (pi I) (pi J) (pi K)) ∧
    ((pi Kᶜ).card = (pi Iᶜ).card + (pi Jᶜ).card → 0 < coefficient (pi Iᶜ) (pi Jᶜ) (pi Kᶜ))

/-- The LR support of degree walls from actual reducing splits gives the
two-sided deformation at every isolated nonlocal strict realization. -/
theorem twoBlockStrictWallCrossings_of_reducingDegreeWallSupport {p q : ℕ}
    (hSupport : TwoBlockReducingDegreeWallSupport p (q + 1)) :
    TwoBlockStrictWallCrossings p q := by
  intro α β hα hβ hα₀ hβ₀ t z hz hReal hLocal
  let γ := hornTraceChart t z
  have hStrict : StrictTwoBlockOutput α β γ := hz.1
  have ht : (∑ i, α i) + ∑ j, β j = t := rfl
  obtain ⟨A, B, hA, hB, hAS, hBS, hCS⟩ := hReal
  have hComm : ∃ S : tracelessHermitian (p + (q + 1)), S ≠ 0 ∧
      Commute S.val A ∧ Commute S.val B := by
    by_contra! hNo
    apply hLocal
    rw [← hCS]
    exact eventually_twoBlockSpectra_of_traceless_commutant hA hB hAS hBS
      (fun S hSA hSB ↦ by_contra fun hS ↦ hNo S hS hSA hSB)
  obtain ⟨S, hS, hSA, hSB⟩ := hComm
  obtain ⟨D, heA, heB, heC⟩ :=
    exists_hermitianCommonSpectralNormalForm_of_traceless_commutant hA.isHermitian hB.isHermitian
      hS hSA hSB
  rw [hAS] at heA
  rw [hBS] at heB
  rw [hCS] at heC
  obtain ⟨eA⟩ := heA
  obtain ⟨eB⟩ := heB
  obtain ⟨eC⟩ := heC
  let I := unpaddedSpectralSlots eA.index (Nat.le_add_right p (q + 1))
  let J := unpaddedSpectralSlots eB.index (Nat.le_add_left (q + 1) p)
  let K : Finset (Fin (p + q + 1)) := selectedSpectralSlots eC.index
  obtain ⟨hPos, hLt, hCard, hEq, hCases⟩ := D.padded_partialTrace_degree_or_cross
    hA.isHermitian hB.isHermitian hAS hBS hCS hα hβ hStrict.1 hα₀ hβ₀ hStrict.2.1 eA eB eC
  have hSupp := hSupport hA hB D hα hβ hStrict.1 hα₀ hβ₀ hStrict.2.1 hAS hBS hCS eA eB eC
  have hK : 0 < K.card := hPos
  have hK' : K.card < p + q + 1 := hLt
  have hKCard : K.card = I.card + J.card := hCard
  have hKSum : (∑ k ∈ K, γ k) = (∑ i ∈ I, α i) + ∑ j ∈ J, β j := hEq
  rcases hCases with hDeg | hDegComp | hCross
  · exact (ne_of_lt (hStrict.2.2 I J K hK hK' hKCard (hSupp.1 hDeg)) hKSum.symm).elim
  · have hI := I.card_le_univ
    have hJ := J.card_le_univ
    have hCompl : Kᶜ.card = p + q + 1 - K.card := by
      simp only [Finset.card_compl, Fintype.card_fin]
    have hComplCard : Kᶜ.card = Iᶜ.card + Jᶜ.card := by
      simp only [Finset.card_compl, Fintype.card_fin] at hI hJ ⊢
      omega
    have hlt := hStrict.2.2 Iᶜ Jᶜ Kᶜ (by omega) (by omega) hComplCard (hSupp.2 hDegComp)
    have hSumI := Finset.sum_compl_add_sum I α
    have hSumJ := Finset.sum_compl_add_sum J β
    have hSumK := Finset.sum_compl_add_sum K γ
    have hTrace : (∑ i, α i) + ∑ j, β j = ∑ k : Fin (p + q + 1), γ k :=
      ht.trans (hornTraceChart_trace t z).symm
    exfalso
    linarith only [hlt, hKSum, hTrace, hSumI, hSumJ, hSumK]
  · obtain ⟨w, hwSlots, hw⟩ := exists_twoBlockTraceWall (α := α) (β := β) hK hK' hKCard
    have hTrace : TraceCondition α β γ := ht.trans (hornTraceChart_trace t z).symm
    have hActive := (hw γ hTrace).mpr hKSum
    exact ⟨w, hActive, TwoBlockTraceWall.crossesLocally_of_spectrum_nhds ht hActive hwSlots rfl hCross⟩

/-- The weak two-block spectral criterion follows from weak
necessity and LR support at actual reducing degree walls. -/
theorem twoBlockSpectra_iff_trace_and_inequalities_of_reducingDegreeWallSupport
    {r₁ r₂ : ℕ} {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ} {γ : Fin (r₁ + r₂) → ℝ}
    (hNec : ∀ a b c, TwoBlockSpectra (r₁ := r₁) (r₂ := r₂) a b c → TwoBlockInequalities a b c)
    (hSupport : TwoBlockReducingDegreeWallSupport r₁ r₂)
    (hα : Antitone α) (hβ : Antitone β) (hγ : Antitone γ)
    (hα₀ : ∀ i, 0 ≤ α i) (hβ₀ : ∀ j, 0 ≤ β j) (hγ₀ : ∀ k, 0 ≤ γ k) :
    TwoBlockSpectra α β γ ↔ TraceCondition α β γ ∧ TwoBlockInequalities α β γ := by
  by_cases hLeft : r₁ = 0
  · subst r₁
    exact twoBlockSpectra_iff_trace_and_inequalities_zero_left α β γ hβ hβ₀
  cases r₂ with
  | zero => exact twoBlockSpectra_iff_trace_and_inequalities_zero_right α β γ hα hα₀
  | succ q =>
    exact twoBlockSpectra_iff_trace_and_inequalities_of_wallCrossings (Nat.pos_of_ne_zero hLeft)
      hNec (twoBlockStrictWallCrossings_of_reducingDegreeWallSupport hSupport)
      hα hβ hγ hα₀ hβ₀ hγ₀

end QtSelection.LR.Horn
