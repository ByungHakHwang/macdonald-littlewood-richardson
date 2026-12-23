import QtSelection.LR.Horn.Spectra.FlagGapCharacters
import QtSelection.LR.Horn.Spectra.SingleFlagTensorTableauSpan
import PartitionDivision.TauCeti.Combinatorics.Young.OfRowLens

/-!
# From flag weights to column lengths

The gaps of a decreasing weight give the repeated prefix lengths.
The final weight is the multiplicity of the full determinant.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n : ℕ}

/-- Adjacent gaps of a finite flag weight with an extra zero at the end. -/
def fullFlagGapCount (a : Fin n → ℕ) (k : Fin n) : ℕ :=
  a k - (if h : k.val+1 < n then a ⟨k.val+1,h⟩ else 0)

theorem fullFlagGapCount_castSucc (a : Fin (n+1) → ℕ) (k : Fin n) :
    fullFlagGapCount a k.castSucc = flagGapCount a k := by
  simp [fullFlagGapCount, flagGapCount]
  rfl

theorem fullFlagGapCount_last (a : Fin (n+1) → ℕ) : fullFlagGapCount a (Fin.last n) = a (Fin.last n) := by
  simp [fullFlagGapCount]

theorem fullFlagGapCount_eq_rowGap (a : Fin n → ℕ) (ha : Antitone a) (k : Fin n) :
    fullFlagGapCount a k =
      (YoungDiagram.ofRowLensFin a ha).rowLen k - (YoungDiagram.ofRowLensFin a ha).rowLen (k.val+1) := by
  rw [YoungDiagram.rowLen_ofRowLensFin a ha k]
  by_cases hk : k.val+1 < n
  · rw [YoungDiagram.rowLen_ofRowLensFin a ha ⟨k.val+1,hk⟩]
    simp [fullFlagGapCount, hk]
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le a ha (Nat.le_of_not_gt hk)]
    simp [fullFlagGapCount, hk]

/-- The tensor using all the gaps, including the final determinant
factor, has the flag minor span of the weight's Young diagram. -/
theorem span_singleFlagTensorPolynomial_fullWeight_eq_flagMinorSpan (a : Fin n → ℕ) (ha : Antitone a) :
    Submodule.span ℂ (Set.range (singleFlagTensorPolynomial (r := fun i : Fin n ↦ i.val+1)
      (fun i ↦ Nat.succ_le_of_lt i.isLt) (fullFlagGapCount a))) =
      flagMinorSpan ℂ (YoungDiagram.colLen_zero_ofRowLensFin_le a ha) := by
  have hgap : fullFlagGapCount a = fun i : Fin n ↦
      (YoungDiagram.ofRowLensFin a ha).rowLen i - (YoungDiagram.ofRowLensFin a ha).rowLen (i.val+1) :=
    funext (fullFlagGapCount_eq_rowGap a ha)
  rw [hgap]
  exact span_singleFlagTensorPolynomial_rowGaps_eq_flagMinorSpan (YoungDiagram.colLen_zero_ofRowLensFin_le a ha) le_rfl

end QtSelection.LR.Horn
