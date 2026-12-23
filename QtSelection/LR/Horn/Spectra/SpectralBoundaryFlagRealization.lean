import QtSelection.LR.Horn.Spectra.FlagSemiInvariantHermitianRealization
import QtSelection.LR.Horn.Spectra.SpectralFlagBoundaryWeights

/-!
# Additive Hermitian realization from three actual flag semi-invariants

The third flag has the gaps of the reversed negative output. A prescribed
trace equality gives a zero-sum Hermitian triple and hence realizes the
original additive spectra.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

/-- A nonzero flag semi-invariant for the three boundary weights realizes
the spectral boundary whenever the prescribed trace condition holds. -/
theorem hermitianSpectra_of_spectralBoundaryFlagSemiInvariant {n : ℕ}
    (D E F : YoungDiagram)
    (hTr : TraceCondition (diagramSpectrum (n := n+1) D) (diagramSpectrum (n := n+1) E)
      (diagramSpectrum (n := n+1) F))
    (P : MvPolynomial (Fin 3 × Fin (n+1) × Fin (n+1)) ℂ) (hP : P ≠ 0)
    (h : FlagSemiInvariant (spectralBoundaryFlagWeight D E F) P) :
    HermitianSpectra (diagramSpectrum (n := n+1) D) (diagramSpectrum E) (diagramSpectrum F) := by
  let v : Fin 3 → Fin (n + 1) → ℝ :=
    ![diagramSpectrum D, diagramSpectrum E, fun i ↦ -diagramSpectrum F i.rev]
  let a : Fin 3 → Fin (n + 1) → ℕ := spectralBoundaryFlagWeight D E F
  have ha (s : Fin 3) : Antitone (a s) := spectralBoundaryFlagWeight_antitone D E F s
  have hv (s : Fin 3) : Antitone (v s) := by
    fin_cases s
    · exact diagramSpectrum_antitone D
    · exact diagramSpectrum_antitone E
    · exact fun i j hij ↦ neg_le_neg (diagramSpectrum_antitone F (Fin.rev_le_rev.mpr hij))
  have hRev : (∑ i : Fin (n + 1), diagramSpectrum F i.rev) = ∑ i : Fin (n + 1), diagramSpectrum F i :=
    Fintype.sum_equiv Fin.revPerm _ _ (fun _ ↦ rfl)
  have hTotal : (∑ s, ∑ i, v s i) = 0 := by
    rw [Fin.sum_univ_three]
    change (∑ i : Fin (n + 1), diagramSpectrum D i) + (∑ i : Fin (n + 1), diagramSpectrum E i) +
      (∑ i : Fin (n + 1), -diagramSpectrum F i.rev) = 0
    simp only [Finset.sum_neg_distrib, hRev]
    unfold TraceCondition at hTr
    rw [hTr, add_neg_cancel]
  have hWeight (s : Fin 3) (i : Fin (n + 1)) :
      (a s i : ℝ) = v s i + if s = 2 then (F.rowLen 0 : ℝ) else 0 := by
    fin_cases s
    · simp [a, v, spectralBoundaryFlagWeight, diagramSpectrum]
    · simp [a, v, spectralBoundaryFlagWeight, diagramSpectrum]
    · have hLe := F.rowLen_anti 0 i.rev.val (Nat.zero_le _)
      change (↑(F.rowLen 0 - F.rowLen i.rev.val : ℕ) : ℝ) =
        -(F.rowLen i.rev.val : ℝ) + F.rowLen 0
      rw [Nat.cast_sub hLe]
      ring
  have hGap (p : Fin 3 × Fin n) :
      (flagGapCount (a p.1) p.2 : ℝ) = spectralListGap (v p.1) p.2 := by
    unfold flagGapCount spectralListGap
    rw [Nat.cast_sub (ha p.1 (Nat.le_succ p.2.val)), hWeight, hWeight]
    ring
  obtain ⟨M, hM, hMZero, hSpec⟩ :=
    exists_hermitian_zeroSum_of_flagSemiInvariant v hv hTotal a ha hGap P hP h
  have hSum : M 0 + M 1 = -M 2 := by
    rw [Fin.sum_univ_three] at hMZero
    exact eq_neg_of_add_eq_zero_left hMZero
  refine ⟨M 0, M 1, hM 0, hM 1, hSpec 0, hSpec 1, ?_⟩
  calc
    sortedSpectrum ((hM 0).add (hM 1)) =
        sortedSpectrum (hM 2).neg := sortedSpectrum_congr hSum _ _
    _ = (fun i ↦ -sortedSpectrum (hM 2) i.rev) := sortedSpectrum_neg_rev (hM 2)
    _ = diagramSpectrum F := by
      rw [hSpec 2]
      funext i
      change -(-diagramSpectrum F i.rev.rev) = _
      rw [Fin.rev_rev, neg_neg]

end QtSelection.LR.Horn
