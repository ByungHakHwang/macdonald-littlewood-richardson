import QtSelection.Macdonald.Pieri.ColumnAssociativity

/-!
# The exact Macdonald coefficient in Stanley's example

The stable coefficient follows by two vertical Pieri steps.
-/

noncomputable section

open QtSelection Macdonald YoungDiagram

namespace QtSelection.Examples

noncomputable local instance : DecidableEq YoungDiagram := Classical.decEq _

private def input : YoungDiagram := ofRowLens [2, 1, 1] (by decide)
private def output : YoungDiagram := ofRowLens [2, 2, 2, 1, 1] (by decide)
private def firstPredecessor : YoungDiagram := ofRowLens [2, 2, 1, 1, 1] (by decide)
private def secondPredecessor : YoungDiagram := ofRowLens [2, 2, 2, 1] (by decide)
private def column (r : ℕ) : YoungDiagram := (LR.rowShape r).transpose
private def columnThree : YoungDiagram := ofRowLens [1, 1, 1] (by decide)
private def columnFour : YoungDiagram := ofRowLens [1, 1, 1, 1] (by decide)

private theorem columnThree_eq : column 3 = columnThree := by
  apply YoungDiagram.ext
  decide +kernel

private theorem columnFour_eq : column 4 = columnFour := by
  apply YoungDiagram.ext
  decide +kernel

/-- Stanley's two equal inputs of shape `(2,1,1)` and output `(2,2,2,1,1)`. -/
def stanleyExample : DiagramTriple := ⟨input, input, output⟩

/-- The six signed hook exponents of Stanley's triple. -/
def stanleyExampleExponents : Hook →₀ ℤ :=
  .single (0, 0) (-3) + .single (0, 1) 2 + .single (0, 2) 1 +
    .single (1, 2) (-2) + .single (1, 3) 1 + .single (1, 4) 1

private theorem vert_of_fin {A B : YoungDiagram} {n : ℕ} (hB : B.colLen 0 ≤ n)
    (h : ∀ i : Fin n, B.rowLen i ≤ A.rowLen i + 1) :
    ∀ i, B.rowLen i ≤ A.rowLen i + 1 := by
  intro i
  by_cases hi : i < n
  · exact h ⟨i, hi⟩
  · rw [rowLen_eq_zero_of_height B (hB.trans (Nat.le_of_not_gt hi))]
    exact Nat.zero_le _

private theorem predecessor_mem (D : YoungDiagram) (hSize : D.card = input.card + 3)
    (hLe : D ≤ output) : D ∈ ({firstPredecessor, secondPredecessor} : Finset YoungDiagram) := by
  have hSize' : output.card = D.card + 1 := by
    rw [hSize]
    decide
  obtain ⟨c, hc, he, hMax⟩ := cells_predecessor_of_le_of_card_succ hLe hSize'
  have corners : ∀ x : ↥output.cells,
      (∀ y : ↥output.cells, x.val.1 ≤ y.val.1 → x.val.2 ≤ y.val.2 → x.val = y.val) →
        x.val = (2, 1) ∨ x.val = (4, 0) := by decide +kernel
  rcases corners ⟨c, hc⟩ (fun y ↦ hMax y.val y.property) with h | h
  · apply Finset.mem_insert.mpr
    left
    apply YoungDiagram.ext
    change c = (2, 1) at h
    rw [← he, h]
    decide +kernel
  · apply Finset.mem_insert.mpr
    right
    apply Finset.mem_singleton.mpr
    apply YoungDiagram.ext
    change c = (4, 0) at h
    rw [← he, h]
    decide +kernel

private theorem extension_mem (D : YoungDiagram) (hSize : D.card = 3 + 1)
    (hLe : column 3 ≤ D) : D ∈ ({input, columnFour} : Finset YoungDiagram) := by
  rcases cells_oneBoxExtension_column hLe hSize with h | h
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (h.trans columnFour_eq))
  · have hCells : insert (0, 1) (column 3).cells = input.cells := by
      rw [columnThree_eq]
      decide +kernel
    have hInput : D = input := YoungDiagram.ext (h.trans hCells)
    rw [hInput]
    exact Finset.mem_insert_self _ _

local notation "b[" a "," l "]" => hookRatio (a, l)
local notation "f[" A "," B "," C "]" => stableStructureCoeff A B C

private theorem firstStep (h :
    f[input, column 3, firstPredecessor] =
      ∏ c ∈ verticalPieriCells input firstPredecessor,
        hookRatio (hook firstPredecessor c) / hookRatio (hook input c)) :
    f[input, column 3, firstPredecessor] =
      b[1,4] / b[1,2] * (b[0,1] / b[0,0] * (b[0,2] / b[0,0])) := by
  rw [h, show verticalPieriCells input firstPredecessor = {(0,0),(0,1),(2,0)} from by
    simp only [verticalPieriCells, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
    decide +kernel]
  simp [Finset.prod_insert,
    show hook input (0, 0) = (1, 2) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel,
    show hook input (0, 1) = (0, 0) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel,
    show hook input (2, 0) = (0, 0) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel,
    show hook firstPredecessor (0, 0) = (1, 4) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel,
    show hook firstPredecessor (0, 1) = (0, 1) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel,
    show hook firstPredecessor (2, 0) = (0, 2) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel]
  field_simp [hookRatio_ne_zero]

private theorem firstFinish (h :
    f[firstPredecessor, column 1, output] =
      ∏ c ∈ verticalPieriCells firstPredecessor output,
        hookRatio (hook output c) / hookRatio (hook firstPredecessor c)) :
    f[firstPredecessor, column 1, output] = b[0,2] / b[0,1] * (b[0,1] / b[0,0]) := by
  rw [h, show verticalPieriCells firstPredecessor output = {(0,1),(1,1)} from by
    simp only [verticalPieriCells, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
    decide +kernel]
  simp [Finset.prod_insert,
    show hook firstPredecessor (0, 1) = (0, 1) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel,
    show hook firstPredecessor (1, 1) = (0, 0) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel,
    show hook output (0, 1) = (0, 2) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel,
    show hook output (1, 1) = (0, 1) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel]
  field_simp [hookRatio_ne_zero]

private theorem secondStep (h :
    f[input, column 3, secondPredecessor] =
      ∏ c ∈ verticalPieriCells input secondPredecessor,
        hookRatio (hook secondPredecessor c) / hookRatio (hook input c)) :
    f[input, column 3, secondPredecessor] = b[1,3] / b[1,2] * (b[0,2] / b[0,0]) := by
  rw [h, show verticalPieriCells input secondPredecessor = {(0,0),(0,1)} from by
    simp only [verticalPieriCells, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
    decide +kernel]
  simp [Finset.prod_insert,
    show hook input (0, 0) = (1, 2) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel,
    show hook input (0, 1) = (0, 0) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel,
    show hook secondPredecessor (0, 0) = (1, 3) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel,
    show hook secondPredecessor (0, 1) = (0, 2) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel]
  field_simp [hookRatio_ne_zero]

private theorem secondFinish (h :
    f[secondPredecessor, column 1, output] =
      ∏ c ∈ verticalPieriCells secondPredecessor output,
        hookRatio (hook output c) / hookRatio (hook secondPredecessor c)) :
    f[secondPredecessor, column 1, output] = b[1,4] / b[1,3] *
      (b[1,3] / b[1,2] * (b[1,2] / b[1,1] * (b[0,1] / b[0,0]))) := by
  rw [h, show verticalPieriCells secondPredecessor output = {(0,0),(1,0),(2,0),(3,0)} from by
    simp only [verticalPieriCells, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
    decide +kernel]
  simp [Finset.prod_insert,
    show hook secondPredecessor (0, 0) = (1, 3) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel,
    show hook secondPredecessor (1, 0) = (1, 2) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel,
    show hook secondPredecessor (2, 0) = (1, 1) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel,
    show hook secondPredecessor (3, 0) = (0, 0) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel,
    show hook output (0, 0) = (1, 4) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel,
    show hook output (1, 0) = (1, 3) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel,
    show hook output (2, 0) = (1, 2) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel,
    show hook output (3, 0) = (0, 1) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel]
  field_simp [hookRatio_ne_zero]

private theorem columnFactor (h :
    f[columnThree, column 1, columnFour] =
      ∏ c ∈ verticalPieriCells columnThree columnFour,
        hookRatio (hook columnFour c) / hookRatio (hook columnThree c)) :
    f[columnThree, column 1, columnFour] = b[0,3] / b[0,2] *
      (b[0,2] / b[0,1] * (b[0,1] / b[0,0])) := by
  rw [h, show verticalPieriCells columnThree columnFour = {(0,0),(1,0),(2,0)} from by
    simp only [verticalPieriCells, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
    decide +kernel]
  simp [Finset.prod_insert,
    show hook columnThree (0, 0) = (0, 2) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel,
    show hook columnThree (1, 0) = (0, 1) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel,
    show hook columnThree (2, 0) = (0, 0) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel,
    show hook columnFour (0, 0) = (0, 3) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel,
    show hook columnFour (1, 0) = (0, 2) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel,
    show hook columnFour (2, 0) = (0, 1) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel]
  field_simp [hookRatio_ne_zero]

private theorem directFinish (h :
    f[input, column 4, output] =
      ∏ c ∈ verticalPieriCells input output,
        hookRatio (hook output c) / hookRatio (hook input c)) :
    f[input, column 4, output] = b[1,4] / b[1,2] * (b[0,2] / b[0,0]) := by
  rw [h, show verticalPieriCells input output = {(0,0),(0,1)} from by
    simp only [verticalPieriCells, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
    decide +kernel]
  simp [Finset.prod_insert,
    show hook input (0, 0) = (1, 2) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel,
    show hook input (0, 1) = (0, 0) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel,
    show hook output (0, 0) = (1, 4) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel,
    show hook output (0, 1) = (0, 2) from by
      simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
      decide +kernel]
  field_simp [hookRatio_ne_zero]

private theorem initialFactor (h :
    f[columnThree, column 1, input] =
      ∏ c ∈ verticalPieriCells columnThree input,
        hookRatio (hook input c) / hookRatio (hook columnThree c)) :
    f[columnThree, column 1, input] = 1 := by
  rw [h, show verticalPieriCells columnThree input = ∅ from by
    simp only [verticalPieriCells, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
    decide +kernel, Finset.prod_empty]

private theorem hookIdentity :
    (b[1,4] / b[1,2] * (b[0,1] / b[0,0] * (b[0,2] / b[0,0]))) *
        (b[0,2] / b[0,1] * (b[0,1] / b[0,0])) +
      (b[1,3] / b[1,2] * (b[0,2] / b[0,0])) *
        (b[1,4] / b[1,3] * (b[1,3] / b[1,2] *
          (b[1,2] / b[1,1] * (b[0,1] / b[0,0])))) -
      (b[0,3] / b[0,2] * (b[0,2] / b[0,1] * (b[0,1] / b[0,0]))) *
        (b[1,4] / b[1,2] * (b[0,2] / b[0,0])) = hookProduct stanleyExampleExponents := by
  simp only [stanleyExampleExponents, hookProduct_add, hookProduct_single]
  norm_num only [zpow_neg, zpow_natCast, pow_one]
  simp only [hookRatio]
  field_simp [hookLower_ne_zero, hookUpper_ne_zero]
  simp only [hookLower_eq, hookUpper_eq, Nat.reduceAdd, pow_zero, pow_one, one_mul, mul_one]
  ring

/-- The exact stable coefficient of Stanley's triple gives all six signed exponents. -/
theorem stanleyExample_stableStructureCoeff :
    stableStructureCoeff stanleyExample.left stanleyExample.right stanleyExample.output =
      hookProduct stanleyExampleExponents := by
  classical
  have hAssoc := stableStructureCoeff_assoc_columns_sparse input output 3 1 (by decide)
    {firstPredecessor, secondPredecessor} {input, columnFour}
    (by intro D hD; rcases Finset.mem_insert.mp hD with rfl | hD
        · decide
        · rw [Finset.mem_singleton] at hD; subst D; decide)
    (by intro D hD; rcases Finset.mem_insert.mp hD with rfl | hD
        · decide
        · rw [Finset.mem_singleton] at hD; subst D; decide)
    (fun D hD _ _ hLe _ ↦ predecessor_mem D hD hLe)
    (fun D hD hLe _ ↦ extension_mem D hD hLe)
  change (∑ D ∈ {firstPredecessor, secondPredecessor},
      f[input, column 3, D] * f[D, column 1, output]) =
    ∑ D ∈ {input, columnFour}, f[column 3, column 1, D] * f[input, D, output] at hAssoc
  have hne₁ : firstPredecessor ≠ secondPredecessor := by
    intro h
    exact (by decide : firstPredecessor.cells ≠ secondPredecessor.cells) (congrArg cells h)
  have hne₂ : input ≠ columnFour := by
    intro h
    exact (by decide : input.cells ≠ columnFour.cells) (congrArg cells h)
  simp only [Finset.sum_insert, Finset.mem_singleton, hne₁, hne₂, not_false_eq_true,
    Finset.sum_singleton] at hAssoc
  have hInit : f[column 3, column 1, input] = 1 := by
    rw [columnThree_eq]
    exact initialFactor (stableStructureCoeff_verticalStrip_eq_cellProduct
      (cells_subset_iff.mp (by decide))
      (vert_of_fin (n := 5) (by
        rw [YoungDiagram.colLen_eq_card]; decide)
        (by simp only [YoungDiagram.rowLen_eq_card]; decide)) (by decide))
  have hCol : f[column 3, column 1, columnFour] = b[0,3] / b[0,2] *
      (b[0,2] / b[0,1] * (b[0,1] / b[0,0])) := by
    rw [columnThree_eq]
    exact columnFactor (stableStructureCoeff_verticalStrip_eq_cellProduct
      (cells_subset_iff.mp (by decide))
      (vert_of_fin (n := 5) (by
        rw [YoungDiagram.colLen_eq_card]; decide)
        (by simp only [YoungDiagram.rowLen_eq_card]; decide)) (by decide))
  have hDirect : f[input, columnFour, output] = b[1,4] / b[1,2] * (b[0,2] / b[0,0]) := by
    rw [← columnFour_eq]
    exact directFinish (stableStructureCoeff_verticalStrip_eq_cellProduct
      (cells_subset_iff.mp (by decide))
      (vert_of_fin (n := 5) (by
        rw [YoungDiagram.colLen_eq_card]; decide)
        (by simp only [YoungDiagram.rowLen_eq_card]; decide)) (by decide))
  rw [firstStep (stableStructureCoeff_verticalStrip_eq_cellProduct
      (cells_subset_iff.mp (by decide))
      (vert_of_fin (n := 5) (by rw [YoungDiagram.colLen_eq_card]; decide)
        (by simp only [YoungDiagram.rowLen_eq_card]; decide)) (by decide)),
    firstFinish (stableStructureCoeff_verticalStrip_eq_cellProduct
      (cells_subset_iff.mp (by decide))
      (vert_of_fin (n := 5) (by rw [YoungDiagram.colLen_eq_card]; decide)
        (by simp only [YoungDiagram.rowLen_eq_card]; decide)) (by decide)),
    secondStep (stableStructureCoeff_verticalStrip_eq_cellProduct
      (cells_subset_iff.mp (by decide))
      (vert_of_fin (n := 5) (by rw [YoungDiagram.colLen_eq_card]; decide)
        (by simp only [YoungDiagram.rowLen_eq_card]; decide)) (by decide)),
    secondFinish (stableStructureCoeff_verticalStrip_eq_cellProduct
      (cells_subset_iff.mp (by decide))
      (vert_of_fin (n := 5) (by rw [YoungDiagram.colLen_eq_card]; decide)
        (by simp only [YoungDiagram.rowLen_eq_card]; decide)) (by decide)),
    hInit, hCol, hDirect, one_mul] at hAssoc
  change f[input, input, output] = _
  exact (eq_sub_iff_add_eq.mpr hAssoc.symm).trans hookIdentity

/-- The Littlewood–Richardson coefficient of Stanley's actual triple is one. -/
theorem stanleyExample_lrCoefficient :
    LR.coefficient stanleyExample.left stanleyExample.right stanleyExample.output = 1 :=
  lrCoefficient_eq_one_of_stableStructureCoeff_eq_hookProduct _ _ _
    stanleyExampleExponents stanleyExample_stableStructureCoeff

end QtSelection.Examples
