import QtSelection.SelectedCells

/-!
# Classifying selections for a signed hook table

A tagged selection realizes a prescribed hook product exactly when its
signed counts give the prescribed exponent of every hook.
-/

namespace QtSelection.DiagramTriple

/-- The signed hook exponents of the selected cells. -/
noncomputable def selectedCellHookTable (T : DiagramTriple)
    (S : Finset (Role × (ℕ × ℕ))) : Hook →₀ ℤ :=
  let h (p : Role × (ℕ × ℕ)) := hook (T.diagram p.1) p.2
  cellHookTable (S.filter fun p ↦ p.1 = .output) h -
    cellHookTable (S.filter fun p ↦ p.1 = .left) h -
    cellHookTable (S.filter fun p ↦ p.1 = .right) h

@[simp] theorem selectedCellHookTable_apply (T : DiagramTriple)
    (S : Finset (Role × (ℕ × ℕ))) (a l : ℕ) :
    T.selectedCellHookTable S (a, l) =
      (T.selectedHookCount S .output a l : ℤ) -
        T.selectedHookCount S .left a l - T.selectedHookCount S .right a l := by
  rw [selectedCellHookTable, Finsupp.sub_apply, Finsupp.sub_apply,
    cellHookTable_role_apply, cellHookTable_role_apply, cellHookTable_role_apply]

/-- The signed table computes the selected-cell product. -/
theorem selectedCellProduct_eq_hookProduct (T : DiagramTriple)
    (S : Finset (Role × (ℕ × ℕ))) :
    T.selectedCellProduct S = hookProduct (T.selectedCellHookTable S) := by
  simp only [selectedCellProduct, selectedCellHookTable, hookProduct_sub,
    hookProduct_cellHookTable, div_div]

/-- Once the target has a hook product, every selection giving that target
is characterized by its signed count at each hook. -/
theorem selectedCellProduct_eq_hookProduct_iff (T : DiagramTriple)
    (S : Finset (Role × (ℕ × ℕ))) (β : Hook →₀ ℤ) :
    T.selectedCellProduct S = hookProduct β ↔
      ∀ a l : ℕ, (T.selectedHookCount S .output a l : ℤ) -
        T.selectedHookCount S .left a l - T.selectedHookCount S .right a l = β (a, l) := by
  simp only [T.selectedCellProduct_eq_hookProduct, hookProduct_injective.eq_iff,
    Finsupp.ext_iff, Prod.forall, selectedCellHookTable_apply]

end QtSelection.DiagramTriple
