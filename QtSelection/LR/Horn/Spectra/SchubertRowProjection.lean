import QtSelection.LR.Horn.Spectra.SchubertIntersectionDuality
import QtSelection.LR.Horn.Spectra.SchubertRowAssociativityBridge

/-!
# The four-flag projection identity for row Pieri

A degeneration may be applied to the two input flags carrying `B` and a
row `R`. Permuting the four flags and dualizing the output identifies the
other side of associativity with a second application of the same identity.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

/-- The head flags for three input diagram conditions and an output. -/
def schubertQuadrupleHeadIndices (hp : p ≤ n) (A B R C : SchubertLabel n p) : Fin 4 → Finset (Fin n) :=
  ![schubertLabelSlots hp (schubertLabelDual hp A), schubertLabelSlots hp (schubertLabelDual hp B),
    schubertLabelSlots hp (schubertLabelDual hp R), schubertLabelSlots hp C]

@[simp] theorem card_schubertQuadrupleHeadIndices (hp : p ≤ n) (A B R C : SchubertLabel n p) (j : Fin 4) :
    (schubertQuadrupleHeadIndices hp A B R C j).card = p := by
  fin_cases j <;> simp [schubertQuadrupleHeadIndices]

theorem schubertQuadrupleHeadIndices_degree_bound (hp : p ≤ n) (A B R C : SchubertLabel n p)
    (hD : C.val.card = A.val.card + B.val.card + R.val.card) :
    p*(n-p) + ∑ j, (pi (schubertQuadrupleHeadIndices hp A B R C j)).card ≤
      Fintype.card (Fin 4) * (p*(n-p)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_three, Fintype.card_fin]
  have h0 : schubertQuadrupleHeadIndices hp A B R C 0 = schubertLabelSlots hp (schubertLabelDual hp A) := rfl
  have h1 : schubertQuadrupleHeadIndices hp A B R C (0 : Fin 3).succ = schubertLabelSlots hp (schubertLabelDual hp B) := rfl
  have h2 : schubertQuadrupleHeadIndices hp A B R C (1 : Fin 3).succ = schubertLabelSlots hp (schubertLabelDual hp R) := rfl
  have h3 : schubertQuadrupleHeadIndices hp A B R C (2 : Fin 3).succ = schubertLabelSlots hp C := rfl
  simp only [h0, h1, h2, h3, pi_schubertLabelSlots]
  have hA := card_schubertLabel_add_dual hp A
  have hB := card_schubertLabel_add_dual hp B
  have hR := card_schubertLabel_add_dual hp R
  omega

/-- The projection formula for the row condition together with the second
input. Both sides use actual generic incidences. -/
def SchubertRowProjection [Fintype (SchubertLabel n p)] (hp : p ≤ n) : Prop :=
  ∀ (A B R C : SchubertLabel n p) (d : ℕ), R.val = rowShape d →
    ∀ hD : C.val.card = A.val.card + B.val.card + R.val.card,
      headFlagIntersectionNumber (schubertQuadrupleHeadIndices hp A B R C)
        (card_schubertQuadrupleHeadIndices hp A B R C) hp
        (schubertQuadrupleHeadIndices_degree_bound hp A B R C hD) =
      ∑ M, schubertIntersectionNumber hp B R M * schubertIntersectionNumber hp A M C

private theorem fourFlagCount_dual (hp : p ≤ n) (A B R C : SchubertLabel n p)
    (hD : C.val.card = A.val.card + B.val.card + R.val.card)
    (hD' : (schubertLabelDual hp B).val.card = A.val.card + (schubertLabelDual hp C).val.card + R.val.card) :
    headFlagIntersectionNumber (schubertQuadrupleHeadIndices hp A B R C)
      (card_schubertQuadrupleHeadIndices hp A B R C) hp
      (schubertQuadrupleHeadIndices_degree_bound hp A B R C hD) =
    headFlagIntersectionNumber (schubertQuadrupleHeadIndices hp A (schubertLabelDual hp C) R (schubertLabelDual hp B))
      (card_schubertQuadrupleHeadIndices hp A (schubertLabelDual hp C) R (schubertLabelDual hp B)) hp
      (schubertQuadrupleHeadIndices_degree_bound hp A (schubertLabelDual hp C) R (schubertLabelDual hp B) hD') := by
  let e : Equiv.Perm (Fin 4) := Equiv.swap 1 3
  let K := schubertQuadrupleHeadIndices hp A B R C
  let K' := schubertQuadrupleHeadIndices hp A (schubertLabelDual hp C) R (schubertLabelDual hp B)
  have hIdx : K ∘ e = K' := by
    funext j
    fin_cases j <;> simp [K, K', e, schubertQuadrupleHeadIndices, Equiv.swap_apply_def]
  have hBound : p*(n-p) + ∑ j, (pi ((K ∘ e) j)).card ≤ Fintype.card (Fin 4) * (p*(n-p)) := by
    rw [hIdx]
    exact schubertQuadrupleHeadIndices_degree_bound hp _ _ _ _ hD'
  exact (headFlagIntersectionNumber_reindex K e _ hp _ hBound).trans
    (headFlagIntersectionNumber_congr hIdx _ _ hp hBound _)

/-- The projection formula for a fixed factor implies associativity
for that factor and the actual geometric constants. -/
theorem rowPieriAssociative_at_fixedRow_of_schubertRowProjection [Fintype (SchubertLabel n p)]
    (hp : p ≤ n) (R : SchubertLabel n p)
    (hProj : ∀ (A B C : SchubertLabel n p), ∀ hD : C.val.card = A.val.card + B.val.card + R.val.card,
      headFlagIntersectionNumber (schubertQuadrupleHeadIndices hp A B R C)
        (card_schubertQuadrupleHeadIndices hp A B R C) hp
        (schubertQuadrupleHeadIndices_degree_bound hp A B R C hD) =
      ∑ M, schubertIntersectionNumber hp B R M * schubertIntersectionNumber hp A M C) :
    ∀ A B C : SchubertLabel n p,
      ∑ M, schubertIntersectionNumber hp A B M * schubertIntersectionNumber hp M R C =
      ∑ M, schubertIntersectionNumber hp B R M * schubertIntersectionNumber hp A M C := by
  intro A B C
  let c := schubertIntersectionNumber hp
  let D := schubertLabelDual hp
  change ∑ M, c A B M * c M R C = ∑ M, c B R M * c A M C
  by_cases hD : C.val.card = A.val.card + B.val.card + R.val.card
  · have hB := card_schubertLabel_add_dual hp B
    have hC := card_schubertLabel_add_dual hp C
    have hD' : (D B).val.card = A.val.card + (D C).val.card + R.val.card := by
      change (schubertLabelDual hp B).val.card = A.val.card + (schubertLabelDual hp C).val.card + R.val.card
      omega
    have hSum := (hProj A (D C) (D B) hD').symm.trans
      ((fourFlagCount_dual hp A B R C hD hD').symm.trans (hProj A B C hD))
    let e : Equiv.Perm (SchubertLabel n p) := ⟨D, D, schubertLabelDual_dual hp, schubertLabelDual_dual hp⟩
    have hReindex := Equiv.sum_comp e (fun M ↦ c (D C) R M * c A M (D B))
    rw [← hSum, ← hReindex]
    apply Finset.sum_congr rfl
    intro M _
    change c A B M * c M R C = c (D C) R (D M) * c A (D M) (D B)
    have hFirst : c M R C = c (D C) R (D M) := by
      calc
        c M R C = c R M C := schubertIntersectionNumber_comm hp _ _ _
        _ = c R (D C) (D M) := schubertIntersectionNumber_dual hp _ _ _
        _ = c (D C) R (D M) := schubertIntersectionNumber_comm hp _ _ _
    have hSecond : c A B M = c A (D M) (D B) := schubertIntersectionNumber_dual hp _ _ _
    rw [hFirst, hSecond, mul_comm]
  · have hz (X Y Z : SchubertLabel n p) (h : Z.val.card ≠ X.val.card + Y.val.card) : c X Y Z = 0 :=
      schubertIntersectionNumber_eq_zero_of_card_ne hp X Y Z h
    have hLeft : ∑ M, c A B M * c M R C = 0 := by
      apply Finset.sum_eq_zero
      intro M _
      by_cases hm : M.val.card = A.val.card + B.val.card
      · rw [hz M R C (by omega), mul_zero]
      · rw [hz A B M hm, zero_mul]
    have hRight : ∑ M, c B R M * c A M C = 0 := by
      apply Finset.sum_eq_zero
      intro M _
      by_cases hm : M.val.card = B.val.card + R.val.card
      · rw [hz A M C (by omega), mul_zero]
      · rw [hz B R M hm, zero_mul]
    exact hLeft.trans hRight.symm

/-- The row projection formula implies associativity for the actual
geometric constants with one row factor. -/
theorem rowPieriAssociative_of_schubertRowProjection [Fintype (SchubertLabel n p)]
    (hp : p ≤ n) (hProj : SchubertRowProjection hp) : RowPieriAssociative (schubertIntersectionNumber hp) := by
  intro A B R C d hR
  exact rowPieriAssociative_at_fixedRow_of_schubertRowProjection hp R
    (fun X Y Z hD ↦ hProj X Y R Z d hR hD) A B C

/-- For the full enumerative formula it suffices to prove the four-flag
projection identity for a single row factor. -/
theorem topDegreeSchubertIntersectionFormula_of_schubertRowProjection
    (h : ∀ {p : ℕ} (_ : 0 < p) (hq : p < n),
      @SchubertRowProjection n p (schubertLabelFintype hq.le) hq.le) :
    TopDegreeSchubertIntersectionFormula n := by
  apply topDegreeSchubertIntersectionFormula_of_rowPieriAssociative
  intro p hp₀ hq
  let _ := schubertLabelFintype hq.le
  exact rowPieriAssociative_of_schubertRowProjection hq.le (h hp₀ hq)

end QtSelection.LR.Horn
