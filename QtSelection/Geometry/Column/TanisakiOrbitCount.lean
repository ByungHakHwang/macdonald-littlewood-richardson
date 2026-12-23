import QtSelection.Geometry.Column.TanisakiAssignmentCount
import QtSelection.Geometry.Column.TanisakiOrbitEvaluation
import QtSelection.Geometry.Column.TanisakiRankRecurrence

/-!
# The row deletion recurrence for the assignment orbit
-/

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas

universe u

variable (μ : YoungDiagram) (H : ℕ)

private def nonemptyRowEquiv (hH : μ.colLen 0 ≤ H) :
    {b : Fin H // 0 < μ.rowLen b} ≃ Fin (μ.colLen 0) where
  toFun b := ⟨b.val.val, YoungDiagram.mem_iff_lt_colLen.mp
    (YoungDiagram.mem_iff_lt_rowLen.mpr b.property)⟩
  invFun b := ⟨⟨b.val, b.isLt.trans_le hH⟩, YoungDiagram.mem_iff_lt_rowLen.mp
    (YoungDiagram.mem_iff_lt_colLen.mpr b.isLt)⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl

private theorem rowRemoval_card_assignment (i : OrderedLabel.{u} μ.card)
    (b : Fin H) (hb : b.val < μ.colLen 0) (hH : μ.colLen 0 ≤ H) :
    Fintype.card (FixedFiberAssignment {j : OrderedLabel.{u} μ.card // j ≠ i}
      (fun c : Fin H ↦ μ.rowLen c - if b = c then 1 else 0)) =
      Fintype.card (TanisakiOrbit.{u} (tanisakiRowRemoval μ b) H) := by
  let c := tanisakiRowCorner μ b
  let ν := tanisakiRowRemoval μ b
  have hc : μ.IsCorner c := tanisakiRowCorner_isCorner μ b hb
  have hl : c.1 < H := (YoungDiagram.mem_iff_lt_colLen.mp hc.mem).trans_le
    ((μ.colLen_anti 0 c.2 (Nat.zero_le _)).trans hH)
  let d : Fin H := ⟨c.1, hl⟩
  have hbd : μ.rowLen b = μ.rowLen d :=
    (tanisakiRowCorner_rowLen μ b hb).trans hc.rowLen_eq_snd_add_one.symm
  let e := Equiv.swap b d
  have hw (j : Fin H) : ν.rowLen (e j) = μ.rowLen j - if b = j then 1 else 0 := by
    have hRow (x : Fin H) : ν.rowLen x = if d = x then μ.rowLen x - 1 else μ.rowLen x := by
      rw [show ν = μ.erase c from rfl, hc.rowLen_erase]
      simp only [d, Fin.ext_iff]
    by_cases hbj : j = b
    · subst j
      rw [show e b = d from Equiv.swap_apply_left _ _, hRow, ite_eq_left rfl, ite_eq_left rfl, hbd]
    · by_cases hdj : j = d
      · subst j
        rw [show e d = b from Equiv.swap_apply_right _ _, hRow, ite_eq_right hbj,
          ite_eq_right (Ne.symm hbj), Nat.sub_zero, hbd]
      · rw [show e j = j from Equiv.swap_apply_of_ne_of_ne hbj hdj, hRow,
          ite_eq_right (Ne.symm hdj), ite_eq_right (Ne.symm hbj), Nat.sub_zero]
  have hLabels :
      Fintype.card {j : OrderedLabel.{u} μ.card // j ≠ i} =
        Fintype.card (OrderedLabel.{u} ν.card) := by
    rw [Fintype.card_subtype_compl (· = i), Fintype.card_subtype_eq]
    simp only [Fintype.card_ulift, Fintype.card_fin]
    have h := hc.card_erase
    change ν.card + 1 = μ.card at h
    omega
  exact Fintype.card_congr (fixedFiberAssignment_congr (Fintype.equivOfCardEq hLabels) e hw)

/-- The assignment count is the sum of the counts after removing a box in
each nonempty row, with rows of the same length counted separately. -/
theorem card_tanisakiOrbit_eq_sum_rowRemovals (hH : μ.colLen 0 ≤ H)
    (i : OrderedLabel.{u} μ.card) :
    Fintype.card (TanisakiOrbit.{u} μ H) =
      ∑ j ∈ Finset.range (μ.colLen 0), Fintype.card (TanisakiOrbit.{u} (tanisakiRowRemoval μ j) H) := by
  classical
  have hCount := card_fixedFiberAssignment (fun j : Fin H ↦ μ.rowLen j) i
  refine Eq.trans ?_ (Eq.trans hCount ?_)
  · exact congrArg (fun f : Fintype (TanisakiOrbit.{u} μ H) ↦ @Fintype.card _ f)
      (Subsingleton.elim _ _)
  rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv (nonemptyRowEquiv μ H hH) _ _ fun b ↦ ?_
  refine Eq.trans ?_ (rowRemoval_card_assignment μ H i b.val ((nonemptyRowEquiv μ H hH) b).isLt hH)
  exact congrArg (fun f : Fintype (FixedFiberAssignment {j : OrderedLabel.{u} μ.card // j ≠ i}
    (fun c : Fin H ↦ μ.rowLen c - if b.val = c then 1 else 0)) ↦ @Fintype.card _ f)
    (Subsingleton.elim _ _)

variable (K : Type u) [Field K]

/-- The Garsia–Procesi upper bound by the number of assignments. -/
theorem tanisakiQuotient_finrank_le_card_orbit (hH : μ.colLen 0 ≤ H) :
    Module.finrank K (tanisakiQuotient K μ) ≤ Fintype.card (TanisakiOrbit.{u} μ H) := by
  classical
  suffices h : ∀ n : ℕ, ∀ ν : YoungDiagram, ν.card = n → ν.colLen 0 ≤ H →
      Module.finrank K (tanisakiQuotient K ν) ≤ Fintype.card (TanisakiOrbit.{u} ν H) from
    h μ.card μ rfl hH
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ν hn hHν
    by_cases h0 : ν.card = 0
    · have : IsEmpty (OrderedLabel.{u} ν.card) := Fintype.card_eq_zero_iff.mp (by simp [h0])
      have hCells : ν.cells = ∅ := Finset.card_eq_zero.mp h0
      have hRow (j : ℕ) : ν.rowLen j = 0 := by
        by_contra hj
        have hMem : (j, 0) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hj)
        change (j, 0) ∈ ν.cells at hMem
        simp only [hCells, Finset.notMem_empty] at hMem
      let a : TanisakiOrbit.{u} ν H := ⟨isEmptyElim, fun j ↦ by
        rw [hRow]
        apply Finset.card_eq_zero.mpr
        ext i
        exact isEmptyElim i⟩
      have hCard : 0 < Fintype.card (TanisakiOrbit.{u} ν H) := Fintype.card_pos_iff.mpr ⟨a⟩
      have hRank := tanisakiQuotient_finrank_le_factorial K ν
      exact hRank.trans (by rw [congrArg Nat.factorial h0, Nat.factorial_zero]; exact hCard)
    · let i : OrderedLabel.{u} ν.card := ULift.up ⟨0, Nat.pos_of_ne_zero h0⟩
      apply (tanisakiQuotient_finrank_le_sum_rowRemovals K ν i).trans
      rw [card_tanisakiOrbit_eq_sum_rowRemovals ν H hHν i]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj' := Finset.mem_range.mp hj
      have hCard := tanisakiRowRemoval_card_succ ν j hj'
      have hHeight : (tanisakiRowRemoval ν j).colLen 0 ≤ H := by
        rw [tanisakiRowRemoval, (tanisakiRowCorner_isCorner ν j hj').colLen_erase]
        split <;> omega
      exact ih _ (by omega) _ rfl hHeight

end QtSelection.Geometry.Column
