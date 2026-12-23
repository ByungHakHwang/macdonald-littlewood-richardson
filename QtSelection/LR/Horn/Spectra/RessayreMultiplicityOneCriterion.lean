import QtSelection.LR.Horn.SpectralHiveBridge
import QtSelection.LR.Horn.BoundaryTests
import QtSelection.LR.Horn.Spectra.PaddedWallMultiplicityOne
import QtSelection.LR.Horn.Spectra.TraceUpperDegreeWallTests

/-!
# Ressayre's multiplicity-one tests and integral boundary positivity

Only the multiplicity-one tests are needed to remove the realized degree
walls. The generic enumerative formula licenses those tests, and the
integral spectral boundary implication then supplies LR positivity.
-/

noncomputable section

open Set
open scoped ComplexOrder

namespace QtSelection.LR.Horn

variable {r₁ r₂ : ℕ}

private def ressayreUpperTest (I : Finset (Fin r₁)) (J : Finset (Fin r₂))
    (K : Finset (Fin (r₁+r₂))) : TraceUpperTest (r₁+r₂) :=
  (I.map (Fin.castLEEmb (Nat.le_add_right r₁ r₂)), J.map (Fin.castLEEmb (Nat.le_add_left r₂ r₁)), K)

private theorem ressayreUpperTest_output (I : Finset (Fin r₁)) (J : Finset (Fin r₂))
    (K : Finset (Fin (r₁+r₂))) : (ressayreUpperTest I J K).output = K := rfl

/-- Multiplicity-one upper tests, including the cases controlled by
interlacing when an input set is empty or full. -/
def ressayreMultiplicityOneUpperTests (r₁ r₂ : ℕ) : Set (TraceUpperTest (r₁+r₂)) :=
  {w | ∃ (I : Finset (Fin r₁)) (J : Finset (Fin r₂)) (K : Finset (Fin (r₁+r₂))),
    0 < K.card ∧ K.card < r₁+r₂ ∧ K.card = I.card + J.card ∧
      coefficient (tau I) (tau J) (tau K) = 1 ∧ w = ressayreUpperTest I J K}

private theorem sum_padSpectrum_map_castLE {g n : ℕ} (hg : g ≤ n) (I : Finset (Fin g)) (a : Fin g → ℝ) :
    ∑ i ∈ I.map (Fin.castLEEmb hg), padSpectrum a i = ∑ i ∈ I, a i := by
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  simp [padSpectrum, i.isLt]

private theorem ressayreUpperTest_bound (I : Finset (Fin r₁)) (J : Finset (Fin r₂))
    (K : Finset (Fin (r₁+r₂))) (a : Fin r₁ → ℝ) (b : Fin r₂ → ℝ) :
    (ressayreUpperTest I J K).bound a b = (∑ i ∈ I, a i) + ∑ j ∈ J, b j := by
  simp only [ressayreUpperTest, TraceUpperTest.bound, sum_padSpectrum_map_castLE]

private theorem proper_ressayreUpperTest {w : TraceUpperTest (r₁+r₂)}
    (hw : w ∈ ressayreMultiplicityOneUpperTests r₁ r₂) : w.Proper := by
  obtain ⟨I, J, K, h0, hn, _, _, rfl⟩ := hw
  refine ⟨Finset.card_pos.mp h0, fun he ↦ (Nat.ne_of_lt hn) ?_⟩
  change K = Finset.univ at he
  rw [he, Finset.card_univ, Fintype.card_fin]

private theorem ressayreUpperTests_of_twoBlockInequalities
    {a : Fin r₁ → ℝ} {b : Fin r₂ → ℝ} {c : Fin (r₁+r₂) → ℝ}
    (ht : TraceCondition a b c) (hT : TwoBlockInequalities a b c) :
    TraceUpperTests (ressayreMultiplicityOneUpperTests r₁ r₂) a b c := by
  intro w hw
  obtain ⟨I, J, K, _, _, hCard, hOne, rfl⟩ := hw
  rw [ressayreUpperTest_bound, ressayreUpperTest_output]
  have hPos : 0 < coefficient (pi Iᶜ) (pi Jᶜ) (pi Kᶜ) := by rw [coefficient_pi_compl, hOne]; decide
  have h := (sum_compl_le_iff ht Iᶜ Jᶜ Kᶜ).mpr (hT Iᶜ Jᶜ Kᶜ (card_complement_add hCard) hPos)
  simpa only [compl_compl] using h

private theorem ressayreUpperTests_of_ressayre
    {a : Fin r₁ → ℝ} {b : Fin r₂ → ℝ} {c : Fin (r₁+r₂) → ℝ}
    (ht : TraceCondition a b c) (hi : RessayreInterlacing a b c) (hR : RessayreInequalities a b c) :
    TraceUpperTests (ressayreMultiplicityOneUpperTests r₁ r₂) a b c := by
  classical
  intro w hw
  obtain ⟨I, J, K, _, _, hCard, hOne, rfl⟩ := hw
  rw [ressayreUpperTest_bound, ressayreUpperTest_output]
  have hPos : 0 < coefficient (pi Iᶜ) (pi Jᶜ) (pi Kᶜ) := by rw [coefficient_pi_compl, hOne]; decide
  have hComp := card_complement_add hCard
  by_cases hI : I = ∅ ∨ I = Finset.univ
  · have hI' : Iᶜ = ∅ ∨ Iᶜ = Finset.univ := by rcases hI with h | h <;> simp [h]
    have h := (sum_compl_le_iff ht Iᶜ Jᶜ Kᶜ).mpr
      (twoBlock_test_of_ressayreInterlacing_left_boundary ht hi Iᶜ Jᶜ Kᶜ hI' hComp hPos)
    simpa only [compl_compl] using h
  by_cases hJ : J = ∅ ∨ J = Finset.univ
  · have hJ' : Jᶜ = ∅ ∨ Jᶜ = Finset.univ := by rcases hJ with h | h <;> simp [h]
    have h := (sum_compl_le_iff ht Iᶜ Jᶜ Kᶜ).mpr
      (twoBlock_test_of_ressayreInterlacing_right_boundary ht hi Iᶜ Jᶜ Kᶜ hJ' hComp hPos)
    simpa only [compl_compl] using h
  have proper {g : ℕ} (S : Finset (Fin g)) (h : ¬ (S = ∅ ∨ S = Finset.univ)) : 0 < S.card ∧ S.card < g := by
    refine ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (fun he ↦ h (Or.inl he))), ?_⟩
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_lt_card (Finset.ssubset_univ_iff.mpr (fun he ↦ h (Or.inr he)))
  exact hR I J K (proper I hI).1 (proper I hI).2 (proper J hJ).1 (proper J hJ).2 hCard hOne

private theorem degreeWallSupport_ressayreMultiplicityOneUpperTests
    (hFormula : TopDegreeSchubertIntersectionFormula (r₁+r₂)) :
    TwoBlockDegreeWallTestSupport r₁ r₂ (ressayreMultiplicityOneUpperTests r₁ r₂) := by
  intro p q AL BL AR BR hAL hBL hAR hBR a b c ha hb hc ha₀ hb₀ hc₀ hTrace hp hq eA eB eC I J K hD
  have hn : p+q = r₁+r₂ := by simpa using Fintype.card_congr eC.index
  have hPos : 0 < K.card := by simpa only [K, card_selectedSpectralSlots] using hp
  have hLt : K.card < r₁+r₂ := by
    change (selectedSpectralSlots eC.index).card < _
    rw [card_selectedSpectralSlots]
    omega
  have hCard : K.card = I.card + J.card := by
    have hRank := rank_add_eq_of_padded_split hAL hAR hBL hBR eA.index eB.index eC.index
      ha₀ hb₀ hc₀ eA.left_eq eA.right_eq eB.left_eq eB.right_eq eC.left_eq eC.right_eq
    change (selectedSpectralSlots eC.index).card = (unpaddedSpectralSlots eA.index _).card +
      (unpaddedSpectralSlots eB.index _).card
    rw [card_selectedSpectralSlots, card_unpaddedSpectralSlots_eq_rank hAL _ _ ha₀ eA.left_eq,
      card_unpaddedSpectralSlots_eq_rank hBL _ _ hb₀ eB.left_eq, hRank]
  have hEq : (∑ k ∈ K, c k) = (∑ i ∈ I, a i) + ∑ j ∈ J, b j := by
    change (∑ k ∈ eC.leftSlots, c k) = (∑ i ∈ unpaddedSpectralSlots eA.index _, a i) +
      ∑ j ∈ unpaddedSpectralSlots eB.index _, b j
    rw [eC.sum_leftSlots, sum_unpaddedSpectralSlots, sum_unpaddedSpectralSlots, ← eA.left_eq, ← eB.left_eq,
      ← trace_re_eq_sum_sortedSpectrum, ← trace_re_eq_sum_sortedSpectrum,
      ← trace_re_eq_sum_sortedSpectrum, Matrix.trace_add, Complex.add_re]
  rcases hD with hD | hD
  · have hSwapA : unpaddedSpectralSlots (exchangeBlocks eA).index (Nat.le_add_right r₁ r₂) = Iᶜ :=
      unpaddedSpectralSlots_exchangeBlocks eA _
    have hSwapB : unpaddedSpectralSlots (exchangeBlocks eB).index (Nat.le_add_left r₂ r₁) = Jᶜ :=
      unpaddedSpectralSlots_exchangeBlocks eB _
    have hSwapC : selectedSpectralSlots (exchangeBlocks eC).index = Kᶜ :=
      selectedSpectralSlots_exchangeBlocks eC
    have hD' : (pi (selectedSpectralSlots (exchangeBlocks eC).index)ᶜ).card =
        (pi (unpaddedSpectralSlots (exchangeBlocks eA).index (Nat.le_add_right r₁ r₂))ᶜ).card +
        (pi (unpaddedSpectralSlots (exchangeBlocks eB).index (Nat.le_add_left r₂ r₁))ᶜ).card := by
      rwa [hSwapA, hSwapB, hSwapC, compl_compl, compl_compl, compl_compl]
    have hOne := coefficient_one_of_padded_compl_degree_of_intersectionFormula hFormula hq hp
      hAR hBR hAL hBL ha hb hc ha₀ hb₀ hc₀ (exchangeBlocks eA) (exchangeBlocks eB) (exchangeBlocks eC) hD'
    have hOne' : coefficient (pi I) (pi J) (pi K) = 1 := by
      change coefficient (pi (unpaddedSpectralSlots (exchangeBlocks eA).index _)ᶜ)
        (pi (unpaddedSpectralSlots (exchangeBlocks eB).index _)ᶜ)
        (pi (selectedSpectralSlots (exchangeBlocks eC).index)ᶜ) = 1 at hOne
      rwa [hSwapA, hSwapB, hSwapC, compl_compl, compl_compl, compl_compl] at hOne
    have hT : coefficient (tau Iᶜ) (tau Jᶜ) (tau Kᶜ) = 1 := by
      rw [← coefficient_pi_compl, compl_compl, compl_compl, compl_compl, hOne']
    have hK : Kᶜ.card = r₁+r₂-K.card := by rw [Finset.card_compl, Fintype.card_fin]
    refine ⟨ressayreUpperTest Iᶜ Jᶜ Kᶜ, ⟨Iᶜ, Jᶜ, Kᶜ, by omega, by omega, card_complement_add hCard, hT, rfl⟩, ?_⟩
    rw [ressayreUpperTest_bound]
    change (∑ k ∈ Kᶜ, c k) = (∑ i ∈ Iᶜ, a i) + ∑ j ∈ Jᶜ, b j
    have hA := Finset.sum_compl_add_sum I a
    have hB := Finset.sum_compl_add_sum J b
    have hC := Finset.sum_compl_add_sum K c
    unfold TraceCondition at hTrace
    linarith only [hA, hB, hC, hEq, hTrace]
  · have hOne := coefficient_one_of_padded_compl_degree_of_intersectionFormula hFormula hp hq
      hAL hBL hAR hBR ha hb hc ha₀ hb₀ hc₀ eA eB eC hD
    have hT : coefficient (tau I) (tau J) (tau K) = 1 := (coefficient_pi_compl I J K).symm.trans hOne
    refine ⟨ressayreUpperTest I J K, ⟨I, J, K, hPos, hLt, hCard, hT, rfl⟩, ?_⟩
    rwa [ressayreUpperTest_bound, ressayreUpperTest_output]

/-- Ressayre's trace, interlacing and multiplicity-one tests realize actual
two-block spectra under the generic Schubert intersection formula. -/
theorem twoBlockSpectra_of_ressayre_of_intersectionFormula
    (hFormula : TopDegreeSchubertIntersectionFormula (r₁+r₂))
    {a : Fin r₁ → ℝ} {b : Fin r₂ → ℝ} {c : Fin (r₁+r₂) → ℝ}
    (ha : Antitone a) (hb : Antitone b) (hc : Antitone c)
    (ha₀ : ∀ i, 0 ≤ a i) (hb₀ : ∀ j, 0 ≤ b j) (hc₀ : ∀ k, 0 ≤ c k)
    (ht : TraceCondition a b c) (hi : RessayreInterlacing a b c) (hR : RessayreInequalities a b c) :
    TwoBlockSpectra a b c := by
  by_cases hLeft : r₁ = 0
  · subst r₁
    apply (twoBlockSpectra_iff_trace_and_inequalities_zero_left a b c hb hb₀).mpr
    exact ⟨ht, twoBlockInequalities_of_ressayreInterlacing_of_proper_tests ht hi (fun _ _ _ _ h _ _ _ _ ↦ (Nat.not_lt_zero _ h).elim)⟩
  cases r₂ with
  | zero =>
    apply (twoBlockSpectra_iff_trace_and_inequalities_zero_right a b c ha ha₀).mpr
    exact ⟨ht, twoBlockInequalities_of_ressayreInterlacing_of_proper_tests ht hi (fun _ _ _ _ _ _ h _ _ ↦ (Nat.not_lt_zero _ h).elim)⟩
  | succ q =>
    have hLR := topDegreeSchubertLR_of_intersectionFormula hFormula
    have hNec (x : Fin r₁ → ℝ) (y : Fin (q+1) → ℝ) (z : Fin (r₁+q+1) → ℝ) (h : TwoBlockSpectra x y z) :=
      ressayreUpperTests_of_twoBlockInequalities (twoBlockSpectra_trace h)
        (twoBlockInequalities_of_classical (twoBlockSpectra_trace h)
          (classicalInequalities_of_topDegreeSchubertLR hLR (hermitianSpectra_of_twoBlockSpectra h)))
    exact (twoBlockSpectra_iff_trace_and_upperTests_of_wallCrossings
      (tests := ressayreMultiplicityOneUpperTests r₁ (q+1)) (Nat.pos_of_ne_zero hLeft)
      (fun _ ↦ proper_ressayreUpperTest) hNec
      (traceUpperWallCrossings_of_degreeWallTestSupport r₁ q (degreeWallSupport_ressayreMultiplicityOneUpperTests hFormula))
      ha hb hc ha₀ hb₀ hc₀).mpr ⟨ht, ressayreUpperTests_of_ressayre ht hi hR⟩

/-- Under the enumerative Schubert formula, the integral spectral boundary
implication is exactly the remaining hypothesis of Ressayre sufficiency. -/
theorem ressayreSufficiency_iff_integralSpectralNecessity
    (hFormula : TopDegreeSchubertIntersectionFormula (r₁+r₂)) :
    RessayreSufficiency r₁ r₂ ↔ TwoBlockIntegralSpectralNecessity r₁ r₂ := by
  have hLR := topDegreeSchubertLR_of_intersectionFormula hFormula
  constructor
  · intro hR D E F hD hE hF hSpe
    have ht := twoBlockSpectra_trace hSpe
    exact hR D E F hD hE hF ht (ressayreInterlacing_of_twoBlockSpectra hSpe)
      (ressayreInequalities_of_twoBlock ht (twoBlockInequalities_of_classical ht
        (classicalInequalities_of_topDegreeSchubertLR hLR (hermitianSpectra_of_twoBlockSpectra hSpe))))
  · intro hN D E F hD hE hF ht hi hR
    exact hN D E F hD hE hF (twoBlockSpectra_of_ressayre_of_intersectionFormula hFormula
      (diagramSpectrum_antitone D) (diagramSpectrum_antitone E) (diagramSpectrum_antitone F)
      (diagramSpectrum_nonneg D) (diagramSpectrum_nonneg E) (diagramSpectrum_nonneg F) ht hi hR)

theorem ressayreSufficiency_of_intersectionFormula_of_asymptotic
    (hFormula : TopDegreeSchubertIntersectionFormula (r₁+r₂))
    (hAsym : IntegralHornAsymptoticNecessity (r₁+r₂)) : RessayreSufficiency r₁ r₂ :=
  (ressayreSufficiency_iff_integralSpectralNecessity hFormula).mpr (twoBlockIntegralSpectralNecessity_of_asymptotic hAsym)

end QtSelection.LR.Horn
