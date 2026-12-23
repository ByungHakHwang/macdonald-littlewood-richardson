import QtSelection.LR.Horn.Spectra.GeometricHornIndices
import QtSelection.LR.Horn.Spectra.PaddedHornIndexDegree
import QtSelection.LR.Horn.Spectra.TwoBlockDegreeCriterion

/-!
# The top-degree Schubert comparison for the two-block criterion

For necessity, positive tableau coefficients yield geometric incidence.
For sufficiency, an actual reducing split on a degree wall yields a
top-degree padded geometric incidence. Its coefficient agrees with the
coefficient of the corresponding complementary unpadded test.
-/

noncomputable section

open scoped ComplexOrder

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- The comparison of top-degree Schubert incidence with tableau LR
support, in the index convention of the upper Horn inequalities. -/
def TopDegreeSchubertLR (n : ℕ) : Prop :=
  ∀ I J K : Finset (Fin n), I.card = K.card → J.card = K.card → 0 < K.card → K.card < n →
    (pi K).card = (pi I).card + (pi J).card →
    (GeometricHornIndices I J K ↔ 0 < coefficient (pi I) (pi J) (pi K))

/-- The geometric interpretation of LR support proves the classical
necessary inequalities by spectral compression. -/
theorem classicalInequalities_of_topDegreeSchubertLR {n : ℕ} (hLR : TopDegreeSchubertLR n)
    {α β γ : Fin n → ℝ} (hSpec : HermitianSpectra α β γ) : ClassicalInequalities α β γ := by
  intro I J K hI hJ hK hK' hCoeff
  have hDeg : (pi K).card = (pi I).card + (pi J).card := by
    by_contra h
    rw [coefficient_eq_zero_of_card_ne h] at hCoeff
    omega
  exact ((hLR I J K hI hJ hK hK' hDeg).mpr hCoeff).spectralSum_le hSpec

/-- Exchange the two blocks of a sorted spectral interleaving. -/
def exchangeBlocks {n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ} {c : Fin n → ℝ}
    (e : SortedSpectralInterleaving c a b) : SortedSpectralInterleaving c b a where
  index := (Equiv.sumComm (Fin q) (Fin p)).trans e.index
  left_mono := e.right_mono
  right_mono := e.left_mono
  left_eq := e.right_eq
  right_eq := e.left_eq

theorem selectedSpectralSlots_exchangeBlocks {n p q : ℕ}
    {a : Fin p → ℝ} {b : Fin q → ℝ} {c : Fin n → ℝ}
    (e : SortedSpectralInterleaving c a b) :
    selectedSpectralSlots (exchangeBlocks e).index = (selectedSpectralSlots e.index)ᶜ := by
  ext i
  rw [mem_selectedSpectralSlots, mem_compl_selectedSpectralSlots]
  rfl

theorem unpaddedSpectralSlots_exchangeBlocks {n g p q : ℕ}
    {a : Fin p → ℝ} {b : Fin q → ℝ} {c : Fin n → ℝ}
    (e : SortedSpectralInterleaving c a b) (hg : g ≤ n) :
    unpaddedSpectralSlots (exchangeBlocks e).index hg = (unpaddedSpectralSlots e.index hg)ᶜ := by
  ext i
  rw [mem_unpaddedSpectralSlots, Finset.mem_compl, mem_unpaddedSpectralSlots]
  change (∃ j : Fin q, e.index (.inr j) = Fin.castLEEmb hg i) ↔
    ¬ (∃ j : Fin p, e.index (.inl j) = Fin.castLEEmb hg i)
  rw [← mem_compl_selectedSpectralSlots, Finset.mem_compl, mem_selectedSpectralSlots]

private theorem coefficient_pos_of_compl_degree_of_topDegreeSchubertLR {p q r₁ r₂ : ℕ}
    (hLR : TopDegreeSchubertLR (r₁+r₂)) (hp : 0 < p) (hq : 0 < q)
    {AL BL : Square p} {AR BR : Square q}
    (hAL : AL.IsHermitian) (hBL : BL.IsHermitian) (hAR : AR.IsHermitian) (hBR : BR.IsHermitian)
    {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ} {γ : Fin (r₁+r₂) → ℝ}
    (hα : StrictAnti α) (hβ : StrictAnti β) (hγ : StrictAnti γ)
    (hαpos : ∀ i, 0 < α i) (hβpos : ∀ i, 0 < β i) (hγpos : ∀ i, 0 < γ i)
    (eA : SortedSpectralInterleaving (padSpectrum α : Fin (r₁+r₂) → ℝ)
      (sortedSpectrum hAL) (sortedSpectrum hAR))
    (eB : SortedSpectralInterleaving (padSpectrum β : Fin (r₁+r₂) → ℝ)
      (sortedSpectrum hBL) (sortedSpectrum hBR))
    (eC : SortedSpectralInterleaving γ (sortedSpectrum (hAL.add hBL))
      (sortedSpectrum (hAR.add hBR))) :
    let I := unpaddedSpectralSlots eA.index (Nat.le_add_right r₁ r₂)
    let J := unpaddedSpectralSlots eB.index (Nat.le_add_left r₂ r₁)
    let K := selectedSpectralSlots eC.index
    (pi Kᶜ).card = (pi Iᶜ).card + (pi Jᶜ).card → 0 < coefficient (pi Iᶜ) (pi Jᶜ) (pi Kᶜ) := by
  intro I J K hDegree
  obtain ⟨eA', eB', hA, hB, hZeroA, hZeroB, hInc⟩ :=
    exists_all_coordinateFlagIncidence_of_padded_compl_degree hAL hBL hAR hBR
      hα hβ hγ hαpos hβpos hγpos eA eB eC hDegree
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
    (pi (unpaddedSpectralSlots eB.index (Nat.le_add_left r₂ r₁))ᶜ).card at hDegree
  rw [← hA, ← hB] at hDegree
  have hDeg := degree_eq_of_canonicalPaddedSlots eA'.index eB'.index eC.index hZeroA hZeroB hCard hDegree
  have hGeom : GeometricHornIndices (selectedSpectralSlots eA'.index) (selectedSpectralSlots eB'.index) K :=
    ⟨p, q, eA'.index, eB'.index, eC.index, hp, hq, eA'.left_mono,
      eB'.left_mono, eC.left_mono, rfl, rfl, rfl, hInc⟩
  have hUpper := (hLR _ _ K (by simp [K]) (by simp [K]) hGeom.card_output.1 hGeom.card_output.2 hDeg).mp hGeom
  rw [coefficient_eq_of_canonicalPaddedSlots eA'.index eB'.index eC.index hCard hZeroA hZeroB, hA, hB] at hUpper
  exact hUpper

/-- The top-degree comparison certifies both orientations of every actual
reducing degree wall in the two-block chamber argument. -/
theorem twoBlockReducingDegreeWallSupport_of_topDegreeSchubertLR {r₁ r₂ : ℕ}
    (hLR : TopDegreeSchubertLR (r₁+r₂)) : TwoBlockReducingDegreeWallSupport r₁ r₂ := by
  intro α β γ A B hA hB D hα hβ hγ hα₀ hβ₀ hγ₀ hAS hBS hCS eA eB eC I J K
  let hAL := D.leftA_isHermitian hA.isHermitian
  let hBL := D.leftB_isHermitian hB.isHermitian
  let hAR := D.rightA_isHermitian hA.isHermitian
  let hBR := D.rightB_isHermitian hB.isHermitian
  refine ⟨?_, coefficient_pos_of_compl_degree_of_topDegreeSchubertLR hLR D.p_pos D.q_pos
    hAL hBL hAR hBR hα hβ hγ hα₀ hβ₀ hγ₀ eA eB eC⟩
  have h := coefficient_pos_of_compl_degree_of_topDegreeSchubertLR hLR D.q_pos D.p_pos
    hAR hBR hAL hBL hα hβ hγ hα₀ hβ₀ hγ₀ (exchangeBlocks eA) (exchangeBlocks eB) (exchangeBlocks eC)
  dsimp only at h
  simpa only [selectedSpectralSlots_exchangeBlocks, unpaddedSpectralSlots_exchangeBlocks, compl_compl] using h

/-- The trace condition and the two-block inequalities characterize actual spectra
under the top-degree Schubert-to-tableau comparison alone. -/
theorem twoBlockSpectra_iff_trace_and_inequalities_of_topDegreeSchubertLR {r₁ r₂ : ℕ}
    {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ} {γ : Fin (r₁+r₂) → ℝ}
    (hLR : TopDegreeSchubertLR (r₁+r₂))
    (hα : Antitone α) (hβ : Antitone β) (hγ : Antitone γ)
    (hα₀ : ∀ i, 0 ≤ α i) (hβ₀ : ∀ i, 0 ≤ β i) (hγ₀ : ∀ k, 0 ≤ γ k) :
    TwoBlockSpectra α β γ ↔ TraceCondition α β γ ∧ TwoBlockInequalities α β γ :=
  twoBlockSpectra_iff_trace_and_inequalities_of_reducingDegreeWallSupport
    (fun _ _ _ h ↦ twoBlockInequalities_of_classical (twoBlockSpectra_trace h)
      (classicalInequalities_of_topDegreeSchubertLR hLR (hermitianSpectra_of_twoBlockSpectra h)))
    (twoBlockReducingDegreeWallSupport_of_topDegreeSchubertLR hLR) hα hβ hγ hα₀ hβ₀ hγ₀

end QtSelection.LR.Horn
