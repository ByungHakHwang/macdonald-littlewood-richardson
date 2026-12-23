import QtSelection.Diagram

/-!
# Sums of the arm and leg lengths in a diagram
-/

namespace QtSelection

/-- Total arm length is the sum of zero-based column indices. -/
theorem sum_arm_eq_column_sum (μ : YoungDiagram) :
    (∑ c ∈ μ.cells, arm μ c) = ∑ c ∈ μ.cells, c.2 := by
  let f (c : ↥μ.cells) : ↥μ.cells :=
    ⟨(c.val.1, arm μ c.val), by
      rcases c with ⟨⟨i, j⟩, h⟩
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at h ⊢
      change μ.rowLen i - (j + 1) < μ.rowLen i
      omega⟩
  have hinv : Function.Involutive f := by
    rintro ⟨⟨i, j⟩, h⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at h
    apply Subtype.ext
    change (i, μ.rowLen i - (μ.rowLen i - (j + 1) + 1)) = (i, j)
    exact Prod.ext rfl (by omega)
  let e : ↥μ.cells ≃ ↥μ.cells := ⟨f, f, hinv, hinv⟩
  simpa only [Finset.sum_coe_sort] using
    Fintype.sum_equiv e (fun c ↦ arm μ c.val) (fun c ↦ c.val.2) (fun _ ↦ rfl)

/-- Total leg length is the sum of zero-based row indices. -/
theorem sum_leg_eq_row_sum (μ : YoungDiagram) :
    (∑ c ∈ μ.cells, leg μ c) = ∑ c ∈ μ.cells, c.1 := by
  let f (c : ↥μ.cells) : ↥μ.cells :=
    ⟨(leg μ c.val, c.val.2), by
      rcases c with ⟨⟨i, j⟩, h⟩
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen] at h ⊢
      change μ.colLen j - (i + 1) < μ.colLen j
      omega⟩
  have hinv : Function.Involutive f := by
    rintro ⟨⟨i, j⟩, h⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen] at h
    apply Subtype.ext
    change (μ.colLen j - (μ.colLen j - (i + 1) + 1), j) = (i, j)
    exact Prod.ext (by omega) rfl
  let e : ↥μ.cells ≃ ↥μ.cells := ⟨f, f, hinv, hinv⟩
  simpa only [Finset.sum_coe_sort] using
    Fintype.sum_equiv e (fun c ↦ leg μ c.val) (fun c ↦ c.val.1) (fun _ ↦ rfl)

end QtSelection
