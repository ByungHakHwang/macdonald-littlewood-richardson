import QtSelection.LR.Horn.Spectra.BlockRanks
import QtSelection.LR.Horn.Spectra.CommutantSplit
import QtSelection.LR.Horn.Spectra.SpectralNeighborhood

/-!
# Partial trace walls for positive two-block spectra

At positive output spectra, the independent parts of a common block have
ranks adding to the size of its output block. The partial trace indices can
therefore be chosen in the two unpadded input lists.
-/

noncomputable section

open scoped Matrix Topology ComplexOrder
open Filter

namespace QtSelection.LR.Horn

variable {n r₁ r₂ : ℕ}

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private theorem exists_unpadded_subset {g : ℕ} (hgn : g ≤ n) (α : Fin g → ℝ)
    (I : Finset (Fin n)) (hNonzero : ∀ i ∈ I, padSpectrum α i ≠ 0) :
    ∃ J : Finset (Fin g), J.card = I.card ∧
      (∑ j ∈ J, α j) = ∑ i ∈ I, padSpectrum α i := by
  classical
  let e : Fin g ↪ Fin n := Fin.castLEEmb hgn
  let J := I.preimage e e.injective.injOn
  have hImage : J.map e = I := by
    ext i
    rw [Finset.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact Finset.mem_preimage.mp hj
    · intro hi
      have hi' : i.val < g := by
        by_contra h
        exact hNonzero i hi (dite_eq_right h)
      let j : Fin g := ⟨i.val, hi'⟩
      have hj : e j = i := Fin.ext rfl
      exact ⟨j, Finset.mem_preimage.mpr (hj ▸ hi), hj⟩
  refine ⟨J, ?_, ?_⟩
  · rw [← hImage, Finset.card_map]
  · rw [← hImage, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro j _
    simp [padSpectrum, e, j.isLt]

private theorem rank_eq_card_nonzero_sortedSpectrum {A : Square n} (hA : A.IsHermitian) :
    A.rank = (Finset.univ.filter fun i ↦ sortedSpectrum hA i ≠ 0).card := by
  classical
  rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype, sortedSpectrum_eq_comp]
  have hCount := Fintype.card_congr ((spectrumIndex n).subtypeEquiv
    (p := fun i ↦ hA.eigenvalues (spectrumIndex n i) ≠ 0)
    (q := fun i ↦ hA.eigenvalues i ≠ 0) (fun _ ↦ Iff.rfl))
  rw [Fintype.card_subtype, Fintype.card_subtype] at hCount
  exact hCount.symm

private theorem rank_le_of_padSpectrum {g : ℕ} {A : Square n} (hA : A.IsHermitian)
    (hgn : g ≤ n) (s : Fin g → ℝ) (hSpectrum : sortedSpectrum hA = padSpectrum s) :
    A.rank ≤ g := by
  classical
  rw [rank_eq_card_nonzero_sortedSpectrum hA, hSpectrum]
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ padSpectrum s i ≠ 0
  obtain ⟨J, hCard, _⟩ := exists_unpadded_subset hgn s I
    (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
  change I.card ≤ g
  rw [← hCard]
  simpa only [Fintype.card_fin] using J.card_le_univ

/-- Equally additive partial traces with index sizes respecting the actual two
unpadded input blocks. -/
def HasTwoBlockAdditivePartialTraces (α : Fin r₁ → ℝ) (β : Fin r₂ → ℝ)
    (γ : Fin (r₁ + r₂) → ℝ) : Prop :=
  ∃ (I : Finset (Fin r₁)) (J : Finset (Fin r₂)) (K : Finset (Fin (r₁ + r₂))),
    0 < K.card ∧ K.card < r₁ + r₂ ∧ K.card = I.card + J.card ∧
    (∑ k ∈ K, γ k) = (∑ i ∈ I, α i) + ∑ j ∈ J, β j

private theorem hasTwoBlockAdditivePartialTraces_of_commutant
    {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ} {γ : Fin (r₁ + r₂) → ℝ}
    {A B : Square (r₁ + r₂)} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hα : sortedSpectrum hA = padSpectrum α) (hβ : sortedSpectrum hB = padSpectrum β)
    (hγ : sortedSpectrum (hA.add hB) = γ) (hPos : ∀ i, 0 < γ i)
    {T : tracelessHermitian (r₁ + r₂)} (hT : T ≠ 0)
    (hTA : Commute T.val A) (hTB : Commute T.val B) :
    HasTwoBlockAdditivePartialTraces α β γ := by
  classical
  obtain ⟨U, S, hS, hSProper, hCross⟩ := exists_common_unitary_block_of_traceless_commutant hT hTA hTB
  let E := Unitary.conjStarAlgAut ℂ _ U
  let A' := E A
  let B' := E B
  let hA' : A'.IsHermitian := isHermitian_unitary_conjugate hA U
  let hB' : B'.IsHermitian := isHermitian_unitary_conjugate hB U
  have hα' : sortedSpectrum hA' = padSpectrum α :=
    (sortedSpectrum_unitary_conjugate hA U).trans hα
  have hβ' : sortedSpectrum hB' = padSpectrum β :=
    (sortedSpectrum_unitary_conjugate hB U).trans hβ
  have hγ' : sortedSpectrum (hA'.add hB') = γ := by
    have he : A' + B' = E (A + B) := (map_add E A B).symm
    exact (sortedSpectrum_congr he (hA'.add hB') _).trans
      ((sortedSpectrum_unitary_conjugate (hA.add hB) U).trans hγ)
  have hFull : (A' + B').rank = r₁ + r₂ := by
    rw [rank_eq_card_nonzero_sortedSpectrum (hA'.add hB'), hγ',
      Finset.filter_true_of_mem (fun i _ ↦ (hPos i).ne'), Finset.card_univ, Fintype.card_fin]
  have hRankA := rank_le_of_padSpectrum hA' (Nat.le_add_right r₁ r₂) α hα'
  have hRankB := rank_le_of_padSpectrum hB' (Nat.le_add_left r₂ r₁) β hβ'
  have hTotal : A'.rank + B'.rank = r₁ + r₂ := by
    have hLower : (A' + B').rank ≤ A'.rank + B'.rank := matrix_rank_add_le A' B'
    omega
  have hCrossA (i : Fin (r₁ + r₂)) (hi : i ∈ S) (j : Fin (r₁ + r₂)) (hj : j ∉ S) :
      A' i j = 0 := (hCross i hi j hj).1
  have hCrossB (i : Fin (r₁ + r₂)) (hi : i ∈ S) (j : Fin (r₁ + r₂)) (hj : j ∉ S) :
      B' i j = 0 := (hCross i hi j hj).2
  have hCrossC : ∀ i ∈ S, ∀ j ∉ S, (A' + B') i j = 0 := by
    intro i hi j hj
    simp [hCrossA i hi j hj, hCrossB i hi j hj]
  have hSplit := rank_add_eq_for_principal_block_of_full_rank_sum hA' hB' S hCrossA hCrossB
    hFull hTotal
  obtain ⟨I, hIRank, hINonzero, hISum⟩ := exists_nonzero_rank_indices_principal_block hA' S hCrossA
  obtain ⟨J, hJRank, hJNonzero, hJSum⟩ := exists_nonzero_rank_indices_principal_block hB' S hCrossB
  obtain ⟨K, hKCard, hKSum⟩ := exists_sum_sortedSpectrum_eq_trace_principal_block
    (hA'.add hB') S hCrossC
  rw [hα'] at hINonzero hISum
  rw [hβ'] at hJNonzero hJSum
  rw [hγ'] at hKSum
  obtain ⟨I', hICard, hISum'⟩ := exists_unpadded_subset (Nat.le_add_right r₁ r₂) α I hINonzero
  obtain ⟨J', hJCard, hJSum'⟩ := exists_unpadded_subset (Nat.le_add_left r₂ r₁) β J hJNonzero
  refine ⟨I', J', K, ?_, ?_, ?_, ?_⟩
  · rw [hKCard]
    exact Finset.card_pos.mpr hS
  · rw [hKCard]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSProper)
  · rw [hKCard, hICard, hJCard, hIRank, hJRank, hSplit]
  · rw [hKSum, hISum', hJSum', hISum, hJSum]
    change ((A'.submatrix (fun i : S ↦ i.val) (fun i : S ↦ i.val)) +
      (B'.submatrix (fun i : S ↦ i.val) (fun i : S ↦ i.val))).trace.re = _
    rw [Matrix.trace_add, Complex.add_re]

/-- At positive output, a boundary point of the actual PSD two-block realization
satisfies an additive partial-trace identity using only unpadded input indices. -/
theorem TwoBlockSpectra.hasTwoBlockAdditivePartialTraces_of_boundary {α : Fin r₁ → ℝ}
    {β : Fin r₂ → ℝ} {γ : Fin (r₁ + r₂) → ℝ} (h : TwoBlockSpectra α β γ)
    (hPos : ∀ i, 0 < γ i)
    (hBoundary : ¬ ∀ᶠ s in 𝓝[{s | TraceCondition α β s}] γ,
      Antitone s → TwoBlockSpectra α β s) :
    HasTwoBlockAdditivePartialTraces α β γ := by
  by_contra hNo
  obtain ⟨A, B, hA, hB, hα, hβ, hγ⟩ := h
  apply hBoundary
  rw [← hγ]
  apply eventually_twoBlockSpectra_of_traceless_commutant hA hB hα hβ
  intro T hTA hTB
  by_contra hT
  exact hNo (hasTwoBlockAdditivePartialTraces_of_commutant hA.isHermitian hB.isHermitian
    hα hβ hγ hPos hT hTA hTB)

end QtSelection.LR.Horn
