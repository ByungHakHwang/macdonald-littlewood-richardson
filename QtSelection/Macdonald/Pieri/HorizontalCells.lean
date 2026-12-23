import QtSelection.Macdonald.Duality.Swap
import QtSelection.Macdonald.Pieri.VerticalCells
import QtSelection.SelectedCells

/-!
# The cell product in horizontal Macdonald Pieri

Parameter exchange and transposition invert the vertical Pieri hook ratios.
The resulting product cancels the norm factors in the unchanged columns,
leaving the output and input cells in precisely the changed columns.
-/

namespace QtSelection

/-- All cells of the right input, and the cells of the left input and of the
output in the columns where these two diagrams differ. -/
def DiagramTriple.pieriCells (T : DiagramTriple) : Finset (Role × (ℕ × ℕ)) :=
  T.taggedCells.filter fun p ↦ p.1 = .right ∨ T.left.colLen p.2.2 ≠ T.output.colLen p.2.2

namespace Macdonald

noncomputable section

private def unchangedColumnCells (before after : YoungDiagram) : Finset (ℕ × ℕ) :=
  before.cells.filter fun c ↦ before.colLen c.2 = after.colLen c.2

private theorem unchangedColumnCells_eq (before after : YoungDiagram) :
    unchangedColumnCells before after = unchangedColumnCells after before := by
  ext ⟨i, j⟩
  simp only [unchangedColumnCells, Finset.mem_filter, YoungDiagram.mem_cells,
    YoungDiagram.mem_iff_lt_colLen]
  exact ⟨fun ⟨hi, h⟩ ↦ ⟨h ▸ hi, h.symm⟩, fun ⟨hi, h⟩ ↦ ⟨h ▸ hi, h.symm⟩⟩

private theorem verticalPieriCells_transpose (before after : YoungDiagram) (c : ℕ × ℕ) :
    c ∈ verticalPieriCells before.transpose after.transpose ↔
      c.swap ∈ unchangedColumnCells before after ∧
        before.rowLen c.2 < after.rowLen c.2 := by
  rcases c with ⟨j, i⟩
  simp [verticalPieriCells, unchangedColumnCells, YoungDiagram.mem_transpose, and_assoc]

private theorem hookRatio_eq_of_unchanged_row_column (before after : YoungDiagram)
    {c : ℕ × ℕ} (hr : before.rowLen c.1 = after.rowLen c.1)
    (hc : before.colLen c.2 = after.colLen c.2) :
    hookRatio (hook before c) = hookRatio (hook after c) := by
  simp only [hook, arm, leg, hr, hc]

private theorem swap_verticalPieriCellProduct (T : DiagramTriple) (hT : T.InputsContained) :
    swapQTParameters (∏ c ∈ verticalPieriCells T.left.transpose T.output.transpose,
      hookRatio (hook T.output.transpose c) / hookRatio (hook T.left.transpose c)) =
    ∏ c ∈ unchangedColumnCells T.left T.output,
      hookRatio (hook T.left c) / hookRatio (hook T.output c) := by
  classical
  rw [map_prod]
  let q (c : ℕ × ℕ) := hookRatio (hook T.left c) / hookRatio (hook T.output c)
  have hProd :
      (∏ c ∈ verticalPieriCells T.left.transpose T.output.transpose,
        swapQTParameters (hookRatio (hook T.output.transpose c) /
          hookRatio (hook T.left.transpose c))) =
      ∏ c ∈ (unchangedColumnCells T.left T.output).filter
        (fun c ↦ T.left.rowLen c.1 < T.output.rowLen c.1), q c := by
    apply Finset.prod_bij (fun c _ ↦ c.swap)
    · intro c hc
      exact Finset.mem_filter.mpr ((verticalPieriCells_transpose T.left T.output c).mp hc)
    · intro a _ b _ heq
      exact Prod.swap_injective heq
    · intro c hc
      refine ⟨c.swap, (verticalPieriCells_transpose T.left T.output c.swap).mpr ?_, by simp⟩
      simpa using (Finset.mem_filter.mp hc)
    · intro c _
      rcases c with ⟨j, i⟩
      have hSwap (D : YoungDiagram) : (hook D.transpose (j, i)).swap = hook D (i, j) := by
        change (leg D.transpose (i, j).swap, arm D.transpose (i, j).swap) = hook D (i, j)
        rw [leg_transpose, arm_transpose]
        rfl
      simp only [map_div₀, swapQTParameters_hookRatio, hSwap, q, Prod.swap_prod_mk]
      rw [div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]
  rw [hProd]
  apply Finset.prod_subset (Finset.filter_subset _ _)
  intro c hc hnot
  have hEq := hookRatio_eq_of_unchanged_row_column T.left T.output
      (le_antisymm (rowLen_mono hT.1 c.1) (Nat.le_of_not_gt (fun h ↦
        hnot (Finset.mem_filter.mpr ⟨hc, h⟩)))) (Finset.mem_filter.mp hc).2
  change hookRatio (hook T.left c) / hookRatio (hook T.output c) = 1
  rw [hEq, div_self (hookRatio_ne_zero _)]

private theorem diagramLower_div_upper (D : YoungDiagram) :
    diagramLowerProduct D / diagramUpperProduct D = ∏ c ∈ D.cells, hookRatio (hook D c) := by
  rw [diagramLowerProduct, diagramUpperProduct, ← Finset.prod_div_distrib]
  rfl

private theorem pieriCells_role_prod (T : DiagramTriple) (r : Role) :
    (∏ p ∈ T.pieriCells.filter (fun p ↦ p.1 = r), hookRatio (hook (T.diagram p.1) p.2)) =
      ∏ c ∈ (T.diagram r).cells.filter
        (fun c ↦ r = .right ∨ T.left.colLen c.2 ≠ T.output.colLen c.2),
        hookRatio (hook (T.diagram r) c) := by
  symm
  refine Finset.prod_bij (fun c _ ↦ (r, c)) ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨hc, hr⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨(T.mem_taggedCells r c).mpr ((YoungDiagram.mem_cells c).mp hc), hr⟩, rfl⟩
  · intro c _ d _ h
    exact congrArg Prod.snd h
  · rintro ⟨s, c⟩ hp
    obtain ⟨hp, hs⟩ := Finset.mem_filter.mp hp
    change s = r at hs
    subst s
    obtain ⟨hc, hr⟩ := Finset.mem_filter.mp hp
    exact ⟨c, Finset.mem_filter.mpr
      ⟨(YoungDiagram.mem_cells c).mpr ((T.mem_taggedCells r c).mp hc), hr⟩, rfl⟩
  · intro c _
    rfl

/-- After swapping the parameters and transposing the vertical strip, the
norm ratios convert its cell product to the product over the changed columns
and all cells of the right input. -/
theorem swap_verticalPieriCellProduct_eq_pieriProduct (T : DiagramTriple)
    (hT : T.InputsContained) :
    swapQTParameters (∏ c ∈ verticalPieriCells T.left.transpose T.output.transpose,
      hookRatio (hook T.output.transpose c) / hookRatio (hook T.left.transpose c)) *
      ((diagramLowerProduct T.output / diagramUpperProduct T.output) /
        (diagramLowerProduct T.left / diagramUpperProduct T.left)) /
        (diagramLowerProduct T.right / diagramUpperProduct T.right) =
    T.selectedCellProduct T.pieriCells := by
  classical
  have hLeft := Finset.prod_filter_mul_prod_filter_not T.left.cells
    (fun c ↦ T.left.colLen c.2 = T.output.colLen c.2) (fun c ↦ hookRatio (hook T.left c))
  have hOutput := Finset.prod_filter_mul_prod_filter_not T.output.cells
    (fun c ↦ T.left.colLen c.2 = T.output.colLen c.2) (fun c ↦ hookRatio (hook T.output c))
  have hSame : T.output.cells.filter (fun c ↦ T.left.colLen c.2 = T.output.colLen c.2) =
      unchangedColumnCells T.left T.output := by
    rw [unchangedColumnCells_eq, unchangedColumnCells]
    exact Finset.filter_congr fun c _ ↦ eq_comm
  rw [hSame] at hOutput
  rw [swap_verticalPieriCellProduct T hT, DiagramTriple.selectedCellProduct,
    pieriCells_role_prod, pieriCells_role_prod, pieriCells_role_prod]
  simp only [diagramLower_div_upper, Finset.prod_div_distrib, DiagramTriple.diagram_left,
    DiagramTriple.diagram_right, DiagramTriple.diagram_output, reduceCtorEq, false_or, true_or,
    Finset.filter_true]
  rw [← hLeft, ← hOutput]
  change (∏ c ∈ unchangedColumnCells T.left T.output, _) / _ * (_ / ((∏ c ∈ unchangedColumnCells T.left T.output, _) * _)) / _ = _
  have hNonzero (D : YoungDiagram) (s : Finset (ℕ × ℕ)) :
      (∏ c ∈ s, hookRatio (hook D c)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun c _ ↦ hookRatio_ne_zero _
  field_simp [hNonzero]

end

end Macdonald
end QtSelection
