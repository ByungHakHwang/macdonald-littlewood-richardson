import QtSelection.LR.Horn.Spectra.SchubertPieriStageGraphCenter

/-!
# The scalar gap equation at an intermediate stage

With matched block row and column orders the square residual at zero
pencil parameter reads the one added pivot entry. The remaining row
equations continue to read the changed successor column.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p m : ℕ}

/-- Matching the upper rows and columns also matches the unique
remaining index. -/
theorem pieriStageBlockOrders_last_eq {q : ℕ}
    (e : Fin m ⊕ Fin 1 ≃ Fin q) (c : Fin m ⊕ Unit ≃ Fin q)
    (hAlign : ∀ i, e (.inl i) = c (.inl i)) :
    e (.inr 0) = c (.inr ()) := by
  obtain ⟨i,hi⟩ := e.surjective (c (.inr ()))
  rcases i with i | i
  · rw [hAlign i] at hi
    have h := c.injective hi
    cases h
  · have he : i = 0 := Subsingleton.elim _ _
    rwa [he] at hi

/-- At the special parameter the scalar residual is exactly the
changed entry in the larger pivot row. -/
theorem pieriStageSquareResidual_central_eq_entry
    (a b : Fin p → Fin n) (hb : StrictAnti b) (j : Fin p) (O : Finset (Fin n)) (l : ℕ)
    (hSurvive : b j ∈ ((Finset.univ.image a) ∪ O)ᶜ)
    (hCut : pieriCoordinateCut ((Finset.univ.image a) ∪ O)ᶜ (b j).val < l)
    (hl : l ≤ (((Finset.univ.image a) ∪ O)ᶜ).card)
    (k : Fin (j.val+1)) (e : Fin m ⊕ Fin 1 ≃ Fin (j.val+1)) (c : Fin m ⊕ Unit ≃ Fin (j.val+1))
    (hc : c (.inr ()) = k) (hAlign : ∀ i, e (.inl i) = c (.inl i))
    (t : Fin p → Fin n) (hUnchanged : ∀ i, i ≠ pieriTerminalPrefix j k → t i = (b i).rev)
    (A : Matrix (Fin n) (Fin p) ℂ) (hA : A.submatrix t id = 1) :
    let M := pieriStageSquareMatrix j c ((Finset.univ.image a) ∪ O)ᶜ b l 0 e A
    pieriRowCutResidual M 0 = A (b (pieriTerminalPrefix j k)).rev (pieriTerminalPrefix j k) := by
  dsimp only
  let S := ((Finset.univ.image a) ∪ O)ᶜ
  let M := pieriStageSquareMatrix j c S b l 0 e A
  have hBlock := pieriStageGraphCenter a b hb j O l hSurvive hCut hl k e c hc hAlign t hUnchanged A hA
  dsimp only at hBlock
  change pieriRowCutResidual M 0 = _
  rw [pieriRowCutResidual,rowResidualColumn,hBlock.1,hBlock.2.1,Matrix.det_one,one_smul]
  simp only [Matrix.mulVec_zero,sub_zero]
  change M (.inr 0) (.inr ()) = _
  have hGauge : pieriTerminalHeadGauge S (b j) l 0 = 1 :=
    pieriTerminalHeadGauge_zero S b hb.injective j l hSurvive hCut hl
  have he : e (.inr 0) = k := (pieriStageBlockOrders_last_eq e c hAlign).trans hc
  change ((pieriTerminalHeadGauge S (b j) l 0 * pieriStageColumns j c A).submatrix
    (fun i ↦ (b (pieriTerminalPrefix j (e i))).rev) id) (.inr 0) (.inr ()) = _
  rw [hGauge,Matrix.one_mul]
  change A (b (pieriTerminalPrefix j (e (.inr 0)))).rev (pieriTerminalPrefix j (c (.inr ()))) = _
  rw [he,hc]

end QtSelection.LR.Horn
