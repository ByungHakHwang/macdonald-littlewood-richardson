import QtSelection.LR.Horn.IntegralLists
import QtSelection.LR.Horn.Spectra.Symmetries

/-!
# Integral flag weights for the three spectral boundaries

The two input flag weights are the input partitions. The third is the
reverse output subtracted from its largest part, giving a dominant
nonnegative weight with the same gaps as the negative sum.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n : ℕ}

/-- The natural weights of the two input flags and the determinant
twisted dual of the output flag. -/
def spectralBoundaryFlagWeight (D E F : YoungDiagram) : Fin 3 → Fin n → ℕ :=
  ![fun i ↦ D.rowLen i.val, fun i ↦ E.rowLen i.val, fun i ↦ F.rowLen 0 - F.rowLen i.rev.val]

theorem spectralBoundaryFlagWeight_antitone (D E F : YoungDiagram) (s : Fin 3) :
    Antitone (spectralBoundaryFlagWeight (n := n) D E F s) := by
  intro i j hij
  fin_cases s
  · exact D.rowLen_anti i.val j.val hij
  · exact E.rowLen_anti i.val j.val hij
  · exact Nat.sub_le_sub_left (F.rowLen_anti j.rev.val i.rev.val (Fin.rev_le_rev.mpr hij)) _

/-- Balanced Hermitian matrices with the exact affine eigenvalue
lists matching the three nonnegative flag weights. -/
theorem exists_balanced_spectralBoundaryFlags (D E F : YoungDiagram)
    (hSp : HermitianSpectra (diagramSpectrum (n := n) D) (diagramSpectrum E) (diagramSpectrum F)) :
    ∃ M : Fin 3 → Matrix (Fin n) (Fin n) ℂ, ∃ hM : ∀ s, (M s).IsHermitian,
      (∑ s, M s = 0) ∧ ∀ s i,
        sortedSpectrum (hM s) i = (spectralBoundaryFlagWeight D E F s i : ℝ) -
          (if s = 2 then (F.rowLen 0 : ℝ) else 0) := by
  obtain ⟨A,B,hA,hB,hD,hE,hF⟩ := hSp
  let M : Fin 3 → Matrix (Fin n) (Fin n) ℂ := ![A,B,-(A+B)]
  have hM : ∀ s, (M s).IsHermitian := by
    intro s
    fin_cases s
    · exact hA
    · exact hB
    · exact (hA.add hB).neg
  refine ⟨M,hM,?_⟩
  constructor
  · rw [Fin.sum_univ_three]
    change A + B + -(A+B) = 0
    simp
  · intro s i
    fin_cases s
    · simpa [M, spectralBoundaryFlagWeight, diagramSpectrum] using congrFun hD i
    · simpa [M, spectralBoundaryFlagWeight, diagramSpectrum] using congrFun hE i
    · have hNeg := congrFun (sortedSpectrum_neg_rev (hA.add hB)) i
      change sortedSpectrum ((hA.add hB).neg) i = - sortedSpectrum (hA.add hB) i.rev at hNeg
      rw [congrFun hF i.rev] at hNeg
      have hLe := F.rowLen_anti 0 i.rev.val (Nat.zero_le _)
      change sortedSpectrum ((hA.add hB).neg) i = ((F.rowLen 0 - F.rowLen i.rev.val : ℕ) : ℝ) - (F.rowLen 0 : ℝ)
      rw [hNeg, Nat.cast_sub hLe]
      change -(F.rowLen i.rev.val : ℝ) = _
      ring

/-- The total of the three nonnegative weights is the dimension times
the determinant twist of the dual output weight. -/
theorem sum_spectralBoundaryFlagWeight (D E F : YoungDiagram)
    (hTr : TraceCondition (diagramSpectrum (n := n) D) (diagramSpectrum (n := n) E) (diagramSpectrum (n := n) F)) :
    (∑ s : Fin 3, ∑ i : Fin n, spectralBoundaryFlagWeight D E F s i) = n * F.rowLen 0 := by
  have hCard : (∑ i : Fin n, F.rowLen i.val) =
      (∑ i : Fin n, D.rowLen i.val) + ∑ i : Fin n, E.rowLen i.val := by
    unfold TraceCondition diagramSpectrum at hTr
    exact_mod_cast hTr.symm
  have hRev : ∑ i : Fin n, F.rowLen i.rev.val = ∑ i : Fin n, F.rowLen i.val :=
    Fintype.sum_equiv Fin.revPerm _ _ (fun _ ↦ rfl)
  rw [Fin.sum_univ_three]
  change (∑ i : Fin n, D.rowLen i.val) + (∑ i : Fin n, E.rowLen i.val) +
    (∑ i : Fin n, (F.rowLen 0 - F.rowLen i.rev.val)) = _
  rw [← hCard, ← hRev, ← Finset.sum_add_distrib]
  have hTerm (i : Fin n) : F.rowLen i.rev.val + (F.rowLen 0 - F.rowLen i.rev.val) = F.rowLen 0 :=
    Nat.add_sub_of_le (F.rowLen_anti 0 i.rev.val (Nat.zero_le _))
  calc
    _ = ∑ _i : Fin n, F.rowLen 0 := Finset.sum_congr rfl fun i _ ↦ hTerm i
    _ = _ := by simp

end QtSelection.LR.Horn
