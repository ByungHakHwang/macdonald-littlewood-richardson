import QtSelection.ContentRule.Transposition
import QtSelection.MainResults

/-!
# The hook product of the content rule

For an LR-one triple, the content rule is applied to integer matrices whose
traces are the dimensions of the graded pieces of the tangent space of the
union graph. The matrices enter as hypotheses here. In the application they are
the right projections onto the spaces of readings.
-/

namespace QtSelection.ContentRule

open Matrix _root_.QtSelection.Macdonald

/-- The selected cells give the Macdonald structure constant if the trace of
the matrix of every hook is the exponent plus the number of input cells. -/
theorem stableStructureCoeff_eq_contentSelection (T : DiagramTriple)
    (hOne : LR.coefficient T.left T.right T.output = 1) {β : Hook →₀ ℤ}
    (hβ : stableStructureCoeff T.left T.right T.output = hookProduct β)
    {P : ℕ → ℕ → Cell → Cell → ℤ}
    (hP : ∀ a l, trace (hookMatrix T (P a l) a l) =
      β (a, l) + hookMultiplicity T.left a l + hookMultiplicity T.right a l) :
    stableStructureCoeff T.left T.right T.output = T.selectedCellProduct (contentSelection T P) := by
  obtain ⟨β', hbounds, hβ', hS, -⟩ := MainResults.macdonaldHookFactorization T hOne
  obtain rfl := hookProduct_injective (hβ.symm.trans hβ')
  refine ((hS _).mpr fun a l ↦ ?_).symm
  have hb := hbounds a l
  have hc := card_hookCells T a l
  rw [selectedHookCount_contentSelection (by rw [hP]; omega) (by rw [hP]; omega), hP]
  ring

/-- Both assertions of the theorem on the content rule, for matrices with the
traces and the transposition relation of the right projections. The matrices
are given for every triple, so a self-conjugate triple has only one family. -/
theorem contentSelection_of_projections
    (P : DiagramTriple → ℕ → ℕ → Cell → Cell → ℤ) (T : DiagramTriple)
    (hOne : LR.coefficient T.left T.right T.output = 1) {β : Hook →₀ ℤ}
    (hβ : stableStructureCoeff T.left T.right T.output = hookProduct β)
    (hP : ∀ a l, trace (hookMatrix T (P T a l) a l) =
      β (a, l) + hookMultiplicity T.left a l + hookMultiplicity T.right a l)
    (hTranspose : ∀ a l, TransposeRelation T (P T a l) (P T.transpose l a) a l) :
    stableStructureCoeff T.left T.right T.output =
        T.selectedCellProduct (contentSelection T (P T)) ∧
      ∀ s ∈ T.taggedCells,
        (T.transpose = T ∧ content s = 0 → s ∉ contentSelection T (P T)) ∧
        (¬ (T.transpose = T ∧ content s = 0) → (s ∈ contentSelection T (P T) ↔
          transposeCell s ∉ contentSelection T.transpose (P T.transpose))) := by
  refine ⟨stableStructureCoeff_eq_contentSelection T hOne hβ hP, fun s hs ↦ ?_⟩
  have hs : s.2 ∈ T.diagram s.1 := (T.mem_taggedCells s.1 s.2).mp hs
  refine ⟨fun h ↦ ?_, fun h ↦ mem_contentSelection_transpose (hTranspose _ _)
    (mem_hookCells.mpr ⟨hs, rfl⟩) h⟩
  have hsize : T.output.card = T.left.card + T.right.card := by
    by_contra hd
    exact one_ne_zero (hOne.symm.trans (LR.coefficient_eq_zero_of_card_ne hd))
  refine not_mem_contentSelection_diagonal h.1 hsize (fun a ↦ ?_) hs h.2
  have := hTranspose a a
  rwa [h.1] at this

end QtSelection.ContentRule
