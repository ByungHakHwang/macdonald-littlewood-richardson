import QtSelection.LR.Horn.Spectra.SchubertRowHeadIncidence
import QtSelection.LR.Horn.Spectra.SchubertRowProjection

/-!
# The zero-row case of the four-flag projection identity

The zero-row condition drops out on the open set of invertible frames.
The remaining three incidence conditions have exactly the usual generic
triple count, and the only Pieri summand is the unchanged diagram.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private def omitRowFrameIndex : Fin 3 ↪ Fin 4 :=
  ⟨(2 : Fin 4).succAbove, Fin.succAbove_right_injective⟩

private def omitRowFrameCoordinates (n : ℕ) : (Fin 3 × Fin n × Fin n) ↪ (Fin 4 × Fin n × Fin n) :=
  omitRowFrameIndex.prodMap (Function.Embedding.refl _)

private def zeroRowFiberEquiv (hp : p ≤ n) (hp₀ : 0 < p) (A B R C : SchubertLabel n p)
    (hR : R.val = rowShape 0) (x : Fin 4 × Fin n × Fin n → ℂ)
    (hF : (parameterFrameMatrix x 2).det ≠ 0) :
    HeadFlagIncidenceFiber (schubertQuadrupleHeadIndices hp A B R C) p x ≃
      HeadFlagIncidenceFiber (schubertTripleHeadIndices hp A B C) p (x ∘ omitRowFrameCoordinates n) := by
  have hIndex (j : Fin 3) : schubertQuadrupleHeadIndices hp A B R C (omitRowFrameIndex j) =
      schubertTripleHeadIndices hp A B C j := by
    fin_cases j <;> rfl
  have hMat (j : Fin 3) : parameterFrameMatrix (x ∘ omitRowFrameCoordinates n) j =
      parameterFrameMatrix x (omitRowFrameIndex j) := rfl
  apply Equiv.subtypeEquivRight
  intro W
  constructor
  · rintro ⟨hW, hInc⟩
    refine ⟨hW, fun j a ha ↦ ?_⟩
    rw [← hIndex, hMat]
    exact hInc (omitRowFrameIndex j) a ha
  · rintro ⟨hW, hInc⟩
    have hUse (j : Fin 3) := hInc j
    simp only [← hIndex] at hUse
    refine ⟨hW, fun j a ha ↦ ?_⟩
    fin_cases j
    · exact hUse 0 a ha
    · exact hUse 1 a ha
    · exact zeroRowHeadIncidence hp hp₀ R hR W hW _ hF a ha
    · exact hUse 2 a ha

private theorem headFlagIntersectionNumber_zeroRow (hp : p ≤ n) (hp₀ : 0 < p)
    (A B R C : SchubertLabel n p) (hR : R.val = rowShape 0)
    (hD : C.val.card = A.val.card + B.val.card + R.val.card) :
    headFlagIntersectionNumber (schubertQuadrupleHeadIndices hp A B R C)
      (card_schubertQuadrupleHeadIndices hp A B R C) hp
      (schubertQuadrupleHeadIndices_degree_bound hp A B R C hD) = schubertIntersectionNumber hp A B C := by
  have hD' : C.val.card = A.val.card + B.val.card := by simpa [hR] using hD
  rw [← headFlagIntersectionNumber_schubertTriple hp A B C hD']
  obtain ⟨f, hf, hF⟩ := exists_card_eq_headFlagIntersectionNumber (schubertQuadrupleHeadIndices hp A B R C)
    (card_schubertQuadrupleHeadIndices hp A B R C) hp (schubertQuadrupleHeadIndices_degree_bound hp A B R C hD)
  obtain ⟨g, hg, hG⟩ := exists_card_eq_headFlagIntersectionNumber (schubertTripleHeadIndices hp A B C)
    (card_schubertTripleHeadIndices hp A B C) hp (schubertTripleHeadIndices_degree_bound hp A B C hD')
  let E := omitRowFrameCoordinates n
  have hRename : MvPolynomial.rename E g ≠ 0 := fun hz ↦
    hg (MvPolynomial.rename_injective E E.injective (hz.trans (map_zero _).symm))
  obtain ⟨x, hx⟩ := (dense_eval_ne_zero (mul_ne_zero hf hRename)).nonempty
  change MvPolynomial.eval x (f * MvPolynomial.rename E g) ≠ 0 at hx
  rw [map_mul, mul_ne_zero_iff, MvPolynomial.eval_rename] at hx
  obtain ⟨hxF, _, hnF⟩ := hF x hx.1
  obtain ⟨_, _, hnG⟩ := hG (x ∘ E) hx.2
  rw [← hnF, ← hnG]
  exact Nat.card_congr (zeroRowFiberEquiv hp hp₀ A B R C hR x (hxF 2))

private theorem schubertIntersectionNumber_zeroRow (hp : p ≤ n) (hp₀ : 0 < p) (hq : p < n)
    (B R M : SchubertLabel n p) (hR : R.val = rowShape 0) :
    open scoped Classical in schubertIntersectionNumber hp B R M = if M = B then 1 else 0 := by
  classical
  rw [schubertIntersectionNumber_eq_coefficient_of_row hp hp₀ hq B R M hR, hR, coefficient_rowShape_eq_ite]
  congr 1
  apply propext
  constructor
  · rintro ⟨hS, hC⟩
    apply Subtype.ext
    have hSize : M.val.cells.card ≤ B.val.cells.card := by
      change M.val.card ≤ B.val.card
      omega
    exact (YoungDiagram.ext (Finset.eq_of_subset_of_card_le (YoungDiagram.cells_subset_iff.mpr hS.1) hSize)).symm
  · rintro rfl
    exact ⟨⟨le_rfl, fun _ ↦ Nat.le_succ _⟩, (Nat.add_zero _).symm⟩

/-- The four-flag projection identity holds with a zero row. -/
theorem schubertRowProjection_zero [Fintype (SchubertLabel n p)] (hp : p ≤ n) (hp₀ : 0 < p)
    (hq : p < n) (A B R C : SchubertLabel n p) (hR : R.val = rowShape 0)
    (hD : C.val.card = A.val.card + B.val.card + R.val.card) :
    headFlagIntersectionNumber (schubertQuadrupleHeadIndices hp A B R C)
      (card_schubertQuadrupleHeadIndices hp A B R C) hp
      (schubertQuadrupleHeadIndices_degree_bound hp A B R C hD) =
      ∑ M, schubertIntersectionNumber hp B R M * schubertIntersectionNumber hp A M C := by
  classical
  rw [headFlagIntersectionNumber_zeroRow hp hp₀ A B R C hR hD, Finset.sum_eq_single B]
  · rw [schubertIntersectionNumber_zeroRow hp hp₀ hq B R B hR, ite_eq_left rfl, one_mul]
  · intro M _ hM
    rw [schubertIntersectionNumber_zeroRow hp hp₀ hq B R M hR, ite_eq_right hM, zero_mul]
  · simp

end QtSelection.LR.Horn
