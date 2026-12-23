import QtSelection.LR.Horn.Spectra.FlagColumnHeightEnumeration
import PartitionDivision.TauCeti.Combinatorics.Young.Diagram
import Mathlib.Data.Fintype.BigOperators

/-!
# Degree of the repeated prefix minors

The degree contributed by a column is its height. Summing all the
repeated prefix degrees recovers the size of the Young diagram.
-/

noncomputable section

namespace QtSelection.LR.Horn

/-- The degree of the flag product with the given row gaps. -/
theorem sum_rowGap_mul_height_eq_card {μ : YoungDiagram} {n : ℕ} (h : μ.colLen 0 ≤ n) :
    ∑ i : Fin n, (μ.rowLen i - μ.rowLen (i.val+1)) * (i.val+1) = μ.card := by
  classical
  let e := rowGapPrefixSlotsEquiv h
  have hcard : μ.transpose.card = μ.card := by
    change (μ.cells.map (Equiv.prodComm ℕ ℕ).toEmbedding).card = μ.cells.card
    exact Finset.card_map _
  calc
    _ = ∑ s : RowGapPrefixSlots μ n, (s.1.val + 1) := by
      simp [RowGapPrefixSlots, Fintype.sum_sigma]
    _ = ∑ j : Fin (μ.rowLen 0), μ.colLen j := by
      calc
        _ = ∑ s : RowGapPrefixSlots μ n, μ.colLen (e s) :=
          Finset.sum_congr rfl fun s _ ↦ (colLen_rowGapPrefixSlotsEquiv h s).symm
        _ = _ := e.sum_comp (fun j : Fin (μ.rowLen 0) ↦ μ.colLen j.val)
    _ = μ.transpose.card := by
      have hcols : μ.transpose.colLen 0 ≤ μ.rowLen 0 := by simp [YoungDiagram.colLen_transpose]
      rw [YoungDiagram.card_eq_sum_range_rowLen μ.transpose hcols, ← Fin.sum_univ_eq_sum_range]
      simp [YoungDiagram.rowLen_transpose]
    _ = _ := hcard

end QtSelection.LR.Horn
