module

public import QtSelection.Hook

/-!
# Assigning upper and lower factors to cells

A fixed finite set of tagged cells carries a hook at each cell. Choosing the
cells that receive lower factors determines the full product through the
multiplicity of each hook among the chosen cells.
-/

@[expose] public section

namespace QtSelection

/-- The integer multiplicity of each hook in a finite set of cells. -/
noncomputable def cellHookTable {α : Type*} (cells : Finset α)
    (hooks : α → Hook) : Hook →₀ ℤ :=
  ∑ cell ∈ cells, Finsupp.single (hooks cell) 1

theorem cellHookTable_apply {α : Type*} (cells : Finset α) (hooks : α → Hook) (h : Hook) :
    cellHookTable cells hooks h = ((cells.filter fun cell ↦ hooks cell = h).card : ℤ) := by
  simp only [cellHookTable, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [← Finset.sum_filter]
  simp

theorem hookProduct_cellHookTable {α : Type*} (cells : Finset α) (hooks : α → Hook) :
    hookProduct (cellHookTable cells hooks) = ∏ cell ∈ cells, hookRatio (hooks cell) := by
  simp [cellHookTable, hookProduct_finset_sum]

end QtSelection
