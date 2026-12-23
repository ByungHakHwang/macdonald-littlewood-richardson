import QtSelection.Geometry.Column.AxisSwap

/-!
# Ferrers indices of length three

The two linear diagrams give the curvilinear charts. The remaining diagram has
monomial basis (1,x,y).
-/

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas

universe u

private def lengthThreeHookCells : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (0, 1)}

/-- The Ferrers diagram of shape `(2, 1)`. -/
def lengthThreeHookDiagram : YoungDiagram where
  cells := lengthThreeHookCells
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨k, l⟩ ⟨hik, hjl⟩ h
    change k ≤ i at hik
    change l ≤ j at hjl
    change (i, j) ∈ lengthThreeHookCells at h
    change (k, l) ∈ lengthThreeHookCells
    simp only [lengthThreeHookCells, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at *
    omega

/-- The length-three Ferrers chart whose basis is `1,x,y`. -/
def lengthThreeHookIndex : FerrersIndex.{u} 3 :=
  ⟨⟨lengthThreeHookDiagram, by decide⟩⟩

private theorem lengthThreeColumn_cells :
    (curvilinearColumnDiagram 3).cells = {(0, 0), (1, 0), (2, 0)} := by
  decide

private theorem lengthThreeRow_cells :
    (curvilinearRowIndex.{u} 3).down.val.cells = {(0, 0), (0, 1), (0, 2)} := by
  decide

/-- Every length-three Ferrers index is the column, the row, or the `(2, 1)` hook. -/
theorem ferrersIndex_three_classification (D : FerrersIndex.{u} 3) :
    D = curvilinearColumnIndex 3 ∨ D = curvilinearRowIndex 3 ∨ D = lengthThreeHookIndex := by
  have hd : D.down.val.cells.card = 3 := D.down.property
  have eq_of_subset (E : FerrersIndex.{u} 3) (h : E.down.val.cells ⊆ D.down.val.cells) :
      D = E := by
    apply ULift.ext
    apply Subtype.ext
    apply YoungDiagram.ext
    exact (Finset.eq_of_subset_of_card_le h (by rw [hd]; exact E.down.property.ge)).symm
  by_cases hCol : (2, 0) ∈ D.down.val
  · left
    apply eq_of_subset
    change (curvilinearColumnDiagram 3).cells ⊆ D.down.val.cells
    rw [lengthThreeColumn_cells]
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact D.down.val.up_left_mem (by decide) (by decide) hCol
    · exact D.down.val.up_left_mem (by decide) (by decide) hCol
    · exact hCol
  by_cases hRow : (0, 2) ∈ D.down.val
  · right
    left
    apply eq_of_subset
    rw [lengthThreeRow_cells]
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact D.down.val.up_left_mem (by decide) (by decide) hRow
    · exact D.down.val.up_left_mem (by decide) (by decide) hRow
    · exact hRow
  right
  right
  symm
  apply ULift.ext
  apply Subtype.ext
  apply YoungDiagram.ext
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨i, j⟩ := p
    have hi : i < 2 := by
      by_contra! h
      exact hCol (D.down.val.up_left_mem h (Nat.zero_le j) hp)
    have hj : j < 2 := by
      by_contra! h
      exact hRow (D.down.val.up_left_mem (Nat.zero_le i) h hp)
    have hDiag : (1, 1) ∉ D.down.val := by
      intro hc
      let rectangle : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (0, 1), (1, 1)}
      have hs : rectangle ⊆ D.down.val.cells := by
        intro p hp
        simp only [rectangle, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact D.down.val.up_left_mem (by decide) (by decide) hc
        · exact D.down.val.up_left_mem (by decide) (by decide) hc
        · exact D.down.val.up_left_mem (by decide) (by decide) hc
        · exact hc
      have h := Finset.card_le_card hs
      rw [hd] at h
      exact (by decide : ¬ rectangle.card ≤ 3) h
    have hNot : ¬ (i = 1 ∧ j = 1) := by
      rintro ⟨rfl, rfl⟩
      exact hDiag hp
    change (i, j) ∈ lengthThreeHookCells
    simp only [lengthThreeHookCells, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  · rw [hd]
    exact (lengthThreeHookIndex.{u}.down.property).le

end QtSelection.Geometry.Column
