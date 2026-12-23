import QtSelection.Geometry.Column.AxisSwap

/-!
# The Ferrers indices of length two
-/

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas

universe u

private theorem twoColumn_cells :
    (curvilinearColumnIndex.{u} 2).down.val.cells = {(0, 0), (1, 0)} := by decide

private theorem twoRow_cells :
    (curvilinearRowIndex.{u} 2).down.val.cells = {(0, 0), (0, 1)} := by decide

/-- Every size-two Ferrers diagram is either the single column or the single row. -/
theorem ferrersIndex_two_column_or_row (D : FerrersIndex.{u} 2) :
    D = curvilinearColumnIndex 2 ∨ D = curvilinearRowIndex 2 := by
  have hc : D.down.val.cells.card = 2 := D.down.property
  have hx : ∃ x ∈ D.down.val.cells, x ≠ (0, 0) := by
    obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp hc
    by_cases ha : a = (0, 0)
    · exact ⟨b, hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b), fun hb ↦ hab (ha.trans hb.symm)⟩
    · exact ⟨a, hs ▸ Finset.mem_insert_self a _, ha⟩
  obtain ⟨⟨i, j⟩, hcell, hne⟩ := hx
  have ho : (0, 0) ∈ D.down.val.cells := D.down.val.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hcell
  by_cases hi : 0 < i
  · left
    apply ULift.ext
    apply Subtype.ext
    apply YoungDiagram.ext
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · rw [twoColumn_cells, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨ho, D.down.val.up_left_mem hi (Nat.zero_le _) hcell⟩
    · exact hc.le.trans (curvilinearColumnIndex.{u} 2).down.property.ge
  · right
    have hj : 0 < j := by
      by_contra hj
      exact hne (Prod.ext (by omega) (by omega))
    apply ULift.ext
    apply Subtype.ext
    apply YoungDiagram.ext
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · rw [twoRow_cells, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨ho, D.down.val.up_left_mem (Nat.zero_le _) hj hcell⟩
    · exact hc.le.trans (curvilinearRowIndex.{u} 2).down.property.ge

end QtSelection.Geometry.Column
