import QtSelection.LR.Horn.Spectra.SpectralInterleavingTies
import QtSelection.LR.Horn.Spectra.TwoBlockBoundaryDegree

/-!
# Index sets of a left-first padded spectral split

Changing the order of zero eigenvalues preserves the unpadded index set.
The left-first order chooses the first block of zero slots.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p q g : ℕ} {s : Fin g → ℝ} {a : Fin p → ℝ} {b : Fin q → ℝ}

private theorem padSpectrum_eq_zero_of_ge {i : Fin n} (hi : g ≤ i.val) :
    padSpectrum s i = 0 := by simp [padSpectrum, not_lt.mpr hi]

/-- A positive, simple reading can only use its original ambient position. -/
theorem unpaddedSpectralSlots_eq_of_interleavings (hg : g ≤ n)
    (hs : StrictAnti s) (hPos : ∀ i, 0 < s i)
    (e e' : SortedSpectralInterleaving (padSpectrum s) a b) :
    unpaddedSpectralSlots e.index hg = unpaddedSpectralSlots e'.index hg := by
  have hDir (E E' : SortedSpectralInterleaving (padSpectrum s) a b) :
      unpaddedSpectralSlots E.index hg ⊆ unpaddedSpectralSlots E'.index hg := by
    intro k hk
    obtain ⟨i, hi⟩ := (mem_unpaddedSpectralSlots _ _ k).mp hk
    refine (mem_unpaddedSpectralSlots _ _ k).mpr ⟨i, ?_⟩
    have ha : a i = s k := by
      simpa [hi, padSpectrum, k.isLt] using congrFun E.left_eq i
    have he : padSpectrum s (E'.index (.inl i)) = s k := (congrFun E'.left_eq i).symm.trans ha
    have h : (E'.index (.inl i)).val < g := by
      by_contra! h'
      rw [padSpectrum_eq_zero_of_ge h'] at he
      exact (hPos k).ne' he.symm
    have h' : s ⟨(E'.index (.inl i)).val, h⟩ = s k := by
      simpa only [padSpectrum, dite_eq_left h] using he
    apply Fin.ext
    exact congrArg (fun i : Fin g ↦ i.val) (hs.injective h')
  exact Finset.Subset.antisymm (hDir e e') (hDir e' e)

private theorem card_selected_zeroSlots (e : Fin p ⊕ Fin q ≃ Fin n) (hg : g ≤ n) :
    ((selectedSpectralSlots e).filter fun k ↦ g ≤ k.val).card =
      p - (unpaddedSpectralSlots e hg).card := by
  have h := Finset.card_filter_add_card_filter_not (s := selectedSpectralSlots e)
    (fun k ↦ k.val < g)
  have he : (selectedSpectralSlots e).filter (fun k ↦ k.val < g) =
      (unpaddedSpectralSlots e hg).map (Fin.castLEEmb hg) := by
    ext k
    rw [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨hk, hkg⟩
      have hi := (mem_selectedSpectralSlots e k).mp hk
      exact ⟨⟨k.val, hkg⟩, (mem_unpaddedSpectralSlots e hg _).mpr hi, Fin.ext rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(mem_selectedSpectralSlots e _).mpr ((mem_unpaddedSpectralSlots e hg a).mp ha), a.isLt⟩
  rw [he, Finset.card_map, card_selectedSpectralSlots] at h
  have hNot : (selectedSpectralSlots e).filter (fun k ↦ ¬ k.val < g) =
      (selectedSpectralSlots e).filter (fun k ↦ g ≤ k.val) := by
    ext k
    simp only [Finset.mem_filter, not_lt]
  rw [hNot] at h
  omega

/-- With left-first ties, a padded zero index belongs to the left block
exactly when it occurs in the initial set of left zero slots. -/
theorem mem_selectedSpectralSlots_leftFirst_of_ge
    (hg : g ≤ n) (e : SortedSpectralInterleaving (padSpectrum s) a b)
    (hTie : ∀ i j, a i = b j → e.index (.inl i) < e.index (.inr j))
    {k : Fin n} (hk : g ≤ k.val) :
    k ∈ selectedSpectralSlots e.index ↔
      k.val < g + (p - (unpaddedSpectralSlots e.index hg).card) := by
  let Z := (selectedSpectralSlots e.index).filter (fun j ↦ g ≤ j.val)
  let j₀ : Fin n := ⟨g, hk.trans_lt k.isLt⟩
  have hZ := card_selected_zeroSlots e.index hg
  change Z.card = _ at hZ
  have hBoth {i : Fin p} {j : Fin q}
      (hi : g ≤ (e.index (.inl i)).val) (hj : g ≤ (e.index (.inr j)).val) :
      e.index (.inl i) < e.index (.inr j) := by
    apply hTie
    rw [congrFun e.left_eq i, congrFun e.right_eq j, padSpectrum_eq_zero_of_ge hi,
      padSpectrum_eq_zero_of_ge hj]
  constructor
  · intro hLeft
    obtain ⟨i, hi⟩ := (mem_selectedSpectralSlots e.index k).mp hLeft
    have hSub : Finset.Icc j₀ k ⊆ Z := by
      intro j hj
      have hj₁ := (Finset.mem_Icc.mp hj).1
      have hj₂ := (Finset.mem_Icc.mp hj).2
      change g ≤ j.val at hj₁
      apply Finset.mem_filter.mpr
      refine ⟨?_, hj₁⟩
      by_contra hNot
      obtain ⟨l, hl⟩ := (mem_compl_selectedSpectralSlots e.index j).mp (Finset.mem_compl.mpr hNot)
      exact (hBoth (hi ▸ hk) (hl ▸ hj₁)).not_ge (hi ▸ hl ▸ hj₂)
    have hCard := Finset.card_le_card hSub
    rw [Fin.card_Icc, hZ] at hCard
    change k.val+1-g ≤ _ at hCard
    omega
  · intro hBound
    by_contra hNot
    obtain ⟨j, hj⟩ := (mem_compl_selectedSpectralSlots e.index k).mp (Finset.mem_compl.mpr hNot)
    have hSub : Z ⊆ Finset.Ico j₀ k := by
      intro l hl
      have hslot := (Finset.mem_filter.mp hl).1
      have hge := (Finset.mem_filter.mp hl).2
      obtain ⟨i, hi⟩ := (mem_selectedSpectralSlots e.index l).mp hslot
      exact Finset.mem_Ico.mpr ⟨hge, hi ▸ hj ▸ hBoth (hi ▸ hge) (hj ▸ hk)⟩
    have hCard := Finset.card_le_card hSub
    rw [Fin.card_Ico, hZ] at hCard
    change _ ≤ k.val-g at hCard
    omega

end QtSelection.LR.Horn
