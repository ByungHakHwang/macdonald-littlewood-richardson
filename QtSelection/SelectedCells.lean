import QtSelection.Diagram
import QtSelection.Hook.Assignment

/-!
# Hook counts and hook products of selected cells

A selection is a finite set of cells tagged by their diagram. Its hook product
has the ratios of the selected output cells in the numerator and those of the
selected input cells in the denominator.
-/

namespace QtSelection.DiagramTriple

/-- Count selected cells of a given role and hook. The two input roles are counted separately. -/
def selectedHookCount (T : DiagramTriple) (S : Finset (Role × (ℕ × ℕ))) (r : Role)
    (a l : ℕ) : ℕ :=
  (S.filter fun p => p.1 = r ∧ hook (T.diagram r) p.2 = (a, l)).card

/-- Restricting the hook table to one role counts the selected cells of that role. -/
theorem cellHookTable_role_apply (T : DiagramTriple)
    (S : Finset (Role × (ℕ × ℕ))) (r : Role) (a l : ℕ) :
    cellHookTable (S.filter fun p => p.1 = r) (fun p => hook (T.diagram p.1) p.2) (a, l) =
      (T.selectedHookCount S r a l : ℤ) := by
  rw [cellHookTable_apply, Finset.filter_filter, selectedHookCount]
  congr 2
  ext p
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ => and_congr_right fun hp => by rw [hp]

/-- The ratio product prescribed by the roles of the selected cells. -/
noncomputable def selectedCellProduct (T : DiagramTriple)
    (S : Finset (Role × (ℕ × ℕ))) : QTField :=
      (∏ p ∈ S.filter (fun p => p.1 = .output),
        hookRatio (hook (T.diagram p.1) p.2)) /
      ((∏ p ∈ S.filter (fun p => p.1 = .left),
        hookRatio (hook (T.diagram p.1) p.2)) *
       (∏ p ∈ S.filter (fun p => p.1 = .right),
        hookRatio (hook (T.diagram p.1) p.2)))

end QtSelection.DiagramTriple
