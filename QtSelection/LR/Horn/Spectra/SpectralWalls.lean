import QtSelection.LR.Horn.Spectra.BlockSpectrum
import QtSelection.LR.Horn.Spectra.CommutantSplit
import QtSelection.LR.Horn.Spectra.SpectralNeighborhood

/-!
# Partial-trace identities on the boundary of Hermitian realizations

With fixed input spectra, every boundary point relative to the ordered output
trace slice has a common block decomposition in every Hermitian realization.
Taking the trace on a nontrivial block gives a resonance hyperplane.
-/

noncomputable section

open scoped Matrix Topology
open Filter

namespace QtSelection.LR.Horn

variable {n : ℕ}

/-- The three index subsets specify equally sized, nontrivial spectral blocks
whose partial traces are additive. -/
def HasAdditivePartialTraces (α β γ : Fin n → ℝ) : Prop :=
  ∃ I J K : Finset (Fin n), 0 < I.card ∧ I.card < n ∧ I.card = J.card ∧ I.card = K.card ∧
    (∑ k ∈ K, γ k) = (∑ i ∈ I, α i) + ∑ j ∈ J, β j

/-- A common nonzero traceless Hermitian commutant forces an additive identity
among equally sized proper spectral subsets. -/
theorem hasAdditivePartialTraces_of_traceless_commutant {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    {T : tracelessHermitian n} (hT : T ≠ 0) (hTA : Commute T.val A) (hTB : Commute T.val B) :
    HasAdditivePartialTraces (sortedSpectrum hA) (sortedSpectrum hB)
      (sortedSpectrum (hA.add hB)) := by
  obtain ⟨U, S, hS, hSProper, hCross⟩ := exists_common_unitary_block_of_traceless_commutant hT hTA hTB
  let E := Unitary.conjStarAlgAut ℂ _ U
  let hEA := isHermitian_unitary_conjugate hA U
  let hEB := isHermitian_unitary_conjugate hB U
  obtain ⟨I, J, K, hI, hJ, hK, hSum⟩ := exists_equal_card_index_sums_of_common_block
    hEA hEB S (fun i hi j hj ↦ (hCross i hi j hj).1) (fun i hi j hj ↦ (hCross i hi j hj).2)
  have hESum : sortedSpectrum (hEA.add hEB) = sortedSpectrum (hA.add hB) := by
    have hEq : E A + E B = E (A + B) := (map_add E A B).symm
    exact (sortedSpectrum_congr hEq (hEA.add hEB) _).trans
      (sortedSpectrum_unitary_conjugate (hA.add hB) U)
  rw [hESum, sortedSpectrum_unitary_conjugate hA U, sortedSpectrum_unitary_conjugate hB U] at hSum
  have hSlt : S.card < n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSProper)
  exact ⟨I, J, K, by rw [hI]; exact Finset.card_pos.mpr hS, by rwa [hI], hI.trans hJ.symm, hI.trans hK.symm, hSum⟩

/-- A realized triple away from the partial-trace hyperplanes is locally realizable
throughout its ordered trace slice, keeping the two input spectra fixed. -/
theorem HermitianSpectra.eventually_of_no_additive_partial_traces {α β γ : Fin n → ℝ}
    (h : HermitianSpectra α β γ) (hNo : ¬ HasAdditivePartialTraces α β γ) :
    ∀ᶠ s in 𝓝[{s | TraceCondition α β s}] γ, Antitone s → HermitianSpectra α β s := by
  obtain ⟨A, B, hA, hB, rfl, rfl, rfl⟩ := h
  apply eventually_hermitianSpectra_of_traceless_commutant hA hB
  intro T hTA hTB
  by_contra hT
  exact hNo (hasAdditivePartialTraces_of_traceless_commutant hA hB hT hTA hTB)

end QtSelection.LR.Horn
