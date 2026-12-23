import QtSelection.LR.Horn.Spectra.SchubertIntersectionNumbers

/-!
# Determination of rectangle structure constants by row Pieri

Deleting the first row gives a horizontal Pieri product with coefficient
one at the original diagram. Every other term has fewer boxes below its
first row. This triangularity determines all structure constants from
row Pieri and associativity with the rightmost factor a row.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private def shiftCell (c : ℕ × ℕ) : ℕ × ℕ := (c.1+1, c.2)

private theorem shiftCell_injective : Function.Injective shiftCell := by
  intro a b hab
  apply Prod.ext
  · exact Nat.add_right_cancel (congrArg Prod.fst hab)
  · exact congrArg (fun c ↦ c.2) hab

private def deleteFirstRow (A : YoungDiagram) : YoungDiagram where
  cells := A.cells.preimage shiftCell shiftCell_injective.injOn
  isLowerSet := by
    intro a b hab hb
    simp only [Finset.mem_coe] at hb ⊢
    rw [Finset.mem_preimage] at hb ⊢
    exact A.up_left_mem (Nat.add_le_add_right (Prod.le_def.mp hab).1 1) (Prod.le_def.mp hab).2 hb

private theorem mem_deleteFirstRow (A : YoungDiagram) (c : ℕ × ℕ) :
    c ∈ deleteFirstRow A ↔ shiftCell c ∈ A := by
  change c ∈ A.cells.preimage shiftCell shiftCell_injective.injOn ↔ shiftCell c ∈ A.cells
  rw [Finset.mem_preimage]

private theorem rowLen_deleteFirstRow (A : YoungDiagram) (i : ℕ) :
    (deleteFirstRow A).rowLen i = A.rowLen (i+1) := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_iff_lt_rowLen]
  exact mem_deleteFirstRow A (i, j)

private theorem deleteFirstRow_le (A : YoungDiagram) : deleteFirstRow A ≤ A := by
  intro c hc
  exact A.up_left_mem (Nat.le_succ _) le_rfl ((mem_deleteFirstRow A c).mp hc)

private theorem card_deleteFirstRow_add (A : YoungDiagram) {k : ℕ} (hA : A.colLen 0 ≤ k) :
    A.card = A.rowLen 0 + (deleteFirstRow A).card := by
  rw [YoungDiagram.card_eq_sum_range_rowLen A (N := k+1) (by omega), ← Fin.sum_univ_eq_sum_range,
    Fin.sum_univ_succ, YoungDiagram.card_eq_sum_range_rowLen (deleteFirstRow A)
      ((QtSelection.colLen_mono (deleteFirstRow_le A) 0).trans hA), ← Fin.sum_univ_eq_sum_range]
  simp only [rowLen_deleteFirstRow, Fin.val_zero, Fin.val_succ]

private theorem rowShape_of_deleteFirstRow_card_eq_zero {A : YoungDiagram}
    (h : (deleteFirstRow A).card = 0) : A = rowShape (A.rowLen 0) := by
  have hEmpty : (deleteFirstRow A).cells = ∅ := Finset.card_eq_zero.mp h
  apply YoungDiagram.rowLen_injective
  funext i
  cases i with
  | zero => simp [rowShape_rowLen]
  | succ i =>
    rw [rowShape_rowLen, ite_eq_right (Nat.succ_ne_zero _), ← rowLen_deleteFirstRow]
    by_contra! hi
    have hm : (i, 0) ∈ deleteFirstRow A := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    rw [← YoungDiagram.mem_cells, hEmpty] at hm
    exact Finset.notMem_empty _ hm

private theorem deleteFirstRow_strict_of_other_pieri {A B : YoungDiagram} (hBA : B ≠ A)
    (hStrip : HorizontalStrip (deleteFirstRow A) B) (hCard : B.card = A.card) :
    (deleteFirstRow B).card < (deleteFirstRow A).card := by
  have hTail : deleteFirstRow B ≤ deleteFirstRow A := by
    intro c hc
    have hi := (YoungDiagram.interlacedBy_iff.mp (horizontalStrip_iff_interlacedBy.mp hStrip) c.1).1
    apply YoungDiagram.mem_iff_lt_rowLen.mpr
    have hc' := YoungDiagram.mem_iff_lt_rowLen.mp hc
    rw [rowLen_deleteFirstRow] at hc'
    exact hc'.trans_le hi
  have hSubset := YoungDiagram.cells_subset_iff.mpr hTail
  apply lt_of_le_of_ne (Finset.card_le_card hSubset)
  intro hEq
  have hDiagrams := YoungDiagram.ext (Finset.eq_of_subset_of_card_le hSubset hEq.ge)
  have hFirst : B.rowLen 0 = A.rowLen 0 := by
    have ha := card_deleteFirstRow_add A (le_refl (A.colLen 0))
    have hb := card_deleteFirstRow_add B (le_refl (B.colLen 0))
    rw [hDiagrams] at hb
    omega
  apply hBA
  apply YoungDiagram.rowLen_injective
  funext i
  cases i with
  | zero => exact hFirst
  | succ i => rw [← rowLen_deleteFirstRow, ← rowLen_deleteFirstRow, hDiagrams]

private def deletedLabel (A : SchubertLabel n p) : SchubertLabel n p :=
  ⟨deleteFirstRow A.val, (QtSelection.colLen_mono (deleteFirstRow_le _) 0).trans A.property.1,
    (QtSelection.rowLen_mono (deleteFirstRow_le _) 0).trans A.property.2⟩

private def firstRowLabel (hp : 0 < p) (A : SchubertLabel n p) : SchubertLabel n p :=
  ⟨rowShape (A.val.rowLen 0), by
    rw [rowShape_colLen]
    split_ifs <;> omega, by simpa [rowShape_rowLen] using A.property.2⟩

/-- Associativity of structure constants with the rightmost input a row. -/
def RowPieriAssociative [Fintype (SchubertLabel n p)]
    (c : SchubertLabel n p → SchubertLabel n p → SchubertLabel n p → ℕ) : Prop :=
  ∀ (A B R C : SchubertLabel n p) (d : ℕ), R.val = rowShape d →
    ∑ M, c A B M * c M R C = ∑ M, c B R M * c A M C

/-- Two products with the classical row Pieri constants and row
associativity have identical structure constants. -/
theorem eq_of_rowPieriAssociative [Fintype (SchubertLabel n p)] (hp : 0 < p)
    (f g : SchubertLabel n p → SchubertLabel n p → SchubertLabel n p → ℕ)
    (hf : RowPieriAssociative f) (hg : RowPieriAssociative g)
    (hfRow : ∀ (A R C : SchubertLabel n p) (d : ℕ), R.val = rowShape d →
      f A R C = coefficient A.val R.val C.val)
    (hgRow : ∀ (A R C : SchubertLabel n p) (d : ℕ), R.val = rowShape d →
      g A R C = coefficient A.val R.val C.val) : f = g := by
  classical
  funext A B C
  suffices h : ∀ t : ℕ, ∀ B : SchubertLabel n p, (deleteFirstRow B.val).card = t →
      ∀ A C, f A B C = g A B C from h _ B rfl A C
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro B hB A C
    let d := B.val.rowLen 0
    by_cases hZero : t = 0
    · have hRow := rowShape_of_deleteFirstRow_card_eq_zero (hB.trans hZero)
      rw [hfRow A B C d hRow, hgRow A B C d hRow]
    let T := deletedLabel B
    let R := firstRowLabel hp B
    have hR : R.val = rowShape d := rfl
    have hDeg : B.val.card = T.val.card + d :=
      (card_deleteFirstRow_add B.val B.property.1).trans (Nat.add_comm _ _)
    have hStrip : HorizontalStrip T.val B.val := by
      apply horizontalStrip_iff_interlacedBy.mpr
      apply YoungDiagram.interlacedBy_iff.mpr
      intro i
      change B.val.rowLen (i+1) ≤ (deleteFirstRow B.val).rowLen i ∧
        (deleteFirstRow B.val).rowLen i ≤ B.val.rowLen i
      rw [rowLen_deleteFirstRow]
      exact ⟨le_rfl, B.val.rowLen_anti _ _ (Nat.le_succ _)⟩
    have hOne : coefficient T.val R.val B.val = 1 := by
      rw [hR]
      exact (coefficient_rowShape_eq_one_iff d T.val B.val).mpr ⟨hStrip, hDeg⟩
    have hLess : (deleteFirstRow T.val).card < t := by
      have hp' : 0 < B.val.rowLen 1 := by
        by_contra! hp'
        have hRows : ∀ i, T.val.rowLen i = 0 := fun i ↦ by
          change (deleteFirstRow B.val).rowLen i = 0
          rw [rowLen_deleteFirstRow]
          exact Nat.eq_zero_of_le_zero ((B.val.rowLen_anti 1 (i+1) (by omega)).trans hp')
        have hEmpty := YoungDiagram.card_eq_sum_range_rowLen T.val T.property.1
        simp only [hRows, Finset.sum_const_zero] at hEmpty
        exact hZero (hB.symm.trans hEmpty)
      have hDelete := card_deleteFirstRow_add T.val T.property.1
      change T.val.card = t at hB
      have hp'' : T.val.rowLen 0 = B.val.rowLen 1 := rowLen_deleteFirstRow _ _
      omega
    have hLeft : ∑ M, f A T M * f M R C = ∑ M, g A T M * g M R C := by
      apply Finset.sum_congr rfl
      intro M _
      rw [ih _ hLess T rfl A M, hfRow M R C d hR, hgRow M R C d hR]
    have hAssoc := (hf A T R C d hR).symm.trans (hLeft.trans (hg A T R C d hR))
    rw [← Finset.sum_erase_add _ (fun M ↦ f T R M * f A M C) (Finset.mem_univ B),
      ← Finset.sum_erase_add _ (fun M ↦ g T R M * g A M C) (Finset.mem_univ B),
      hfRow T R B d hR, hgRow T R B d hR, hOne, one_mul, one_mul] at hAssoc
    have hRest : ∑ M ∈ Finset.univ.erase B, f T R M * f A M C =
        ∑ M ∈ Finset.univ.erase B, g T R M * g A M C := by
      apply Finset.sum_congr rfl
      intro M hM
      rw [hfRow T R M d hR, hgRow T R M d hR]
      by_cases hTerm : coefficient T.val R.val M.val = 0
      · rw [hTerm, zero_mul, zero_mul]
      · have hStripM : HorizontalStrip T.val M.val ∧ M.val.card = T.val.card + d := by
          rw [hR] at hTerm
          exact not_not.mp fun h ↦ hTerm ((coefficient_rowShape_eq_zero_iff d T.val M.val).mpr h)
        have hNe : M.val ≠ B.val := fun h ↦ (Finset.mem_erase.mp hM).1 (Subtype.ext h)
        have hLessM := deleteFirstRow_strict_of_other_pieri hNe hStripM.1 (hStripM.2.trans hDeg.symm)
        rw [hB] at hLessM
        rw [ih _ hLessM M rfl A C]
    rw [hRest] at hAssoc
    exact Nat.add_left_cancel hAssoc

end QtSelection.LR.Horn
