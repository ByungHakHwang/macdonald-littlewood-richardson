import QtSelection.LR.Horn.Spectra.PluckerFlagHeadCoordinate
import QtSelection.LR.Horn.Spectra.SingleFlagWeightShape

/-!
# The head character of a full flag weight

The proper prefix gaps recover the dominant weight up to its final
entry. The full determinant factors restore this last entry.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n : ℕ}

private abbrev height (k : Fin n) := k.val+1
private abbrev height_le (k : Fin n) : height k ≤ n := Nat.succ_le_of_lt k.isLt

/-- The head character of the repeated full flag gaps is the monomial
of the original decreasing list. -/
theorem flagTensorHead_fullFlagGapCount (a : Fin n → ℕ) (ha : Antitone a) (u : Fin n → ℂ) :
    flagTensorDiagonalWeight height (fullFlagGapCount a) u (pluckerHeadCoordinate height_le (fullFlagGapCount a)) =
      ∏ i, u i ^ a i := by
  cases n with
  | zero => simp [flagTensorDiagonalWeight]
  | succ n =>
    have hP : (∏ k : Fin (n+1), (∏ i : Fin (k.val+1), u (Fin.castLE (height_le k) i)) ^ fullFlagGapCount a k) =
        flagTensorDiagonalWeight height (fullFlagGapCount a) u (pluckerHeadCoordinate height_le (fullFlagGapCount a)) := by
      simp only [flagTensorDiagonalWeight, Fintype.prod_sigma, pluckerHeadCoordinate, pluckerHeadRowSet_orderEmb]
      exact Finset.prod_congr rfl fun k _ ↦ (Fin.prod_const _ _).symm
    rw [← hP, Fin.prod_univ_castSucc, fullFlagGapCount_last]
    have hLast : (∏ i : Fin (height (Fin.last n)), u (Fin.castLE (height_le (Fin.last n)) i)) =
        ∏ i : Fin (n+1), u i := by
      apply Finset.prod_congr rfl
      intro i _
      exact congrArg u (Fin.ext rfl)
    rw [hLast]
    have hProper := flagPrefixCharacter_eq_partition (ι := Unit) (fun _ ↦ a) (fun _ ↦ ha)
      (fun _ ↦ Matrix.diagonal u)
    have hGap : (∏ k : Fin n, (∏ i : Fin (height k.castSucc), u (Fin.castLE (height_le k.castSucc) i)) ^
        fullFlagGapCount a k.castSucc) = ∏ i, u i ^ (a i - a (Fin.last n)) := by
      simp only [fullFlagGapCount_castSucc]
      simp only [flagPrefixCharacter, Fintype.prod_prod_type, Fintype.prod_unique, Matrix.diagonal_apply_eq] at hProper
      refine Eq.trans ?_ hProper
      apply Finset.prod_congr rfl
      intro k _
      rfl
    rw [hGap, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_add, Nat.sub_add_cancel (ha (Fin.le_last i))]

/-- With multiplicities given directly by row gaps, the head character
has the diagram's row lengths as exponents. -/
theorem flagTensorHead_rowGapCount {μ : YoungDiagram} (h : μ.colLen 0 ≤ n) (u : Fin n → ℂ) :
    flagTensorDiagonalWeight height (fun i : Fin n ↦ μ.rowLen i - μ.rowLen (i.val+1)) u
      (pluckerHeadCoordinate height_le (fun i : Fin n ↦ μ.rowLen i - μ.rowLen (i.val+1))) =
      ∏ i, u i ^ μ.rowLen i.val := by
  let a : Fin n → ℕ := fun i ↦ μ.rowLen i
  have ha : Antitone a := fun i j h ↦ μ.rowLen_anti i j h
  have hμ : YoungDiagram.ofRowLensFin a ha = μ := YoungDiagram.ofRowLensFin_rowLen μ h
  have he : fullFlagGapCount a = fun i : Fin n ↦ μ.rowLen i - μ.rowLen (i.val+1) := by
    funext i
    rw [fullFlagGapCount_eq_rowGap a ha i, hμ]
  have hHead := congrArg (fun N ↦ flagTensorDiagonalWeight height N u (pluckerHeadCoordinate height_le N)) he
  exact hHead.symm.trans (flagTensorHead_fullFlagGapCount a ha u)

end QtSelection.LR.Horn
