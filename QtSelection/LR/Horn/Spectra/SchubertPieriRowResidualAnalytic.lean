import QtSelection.LR.Horn.Spectra.SchubertPieriRowResidualChart

/-!
# Analyticity of the higher row residual equations

The determinant and adjugate in the row cut are polynomial. The
chart equations are analytic wherever the frame entries and plane
columns are analytic.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p m d a : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem analyticAt_mul_entry {ι κ η : Type*} [Fintype κ]
    {A : E → Matrix ι κ ℂ} {B : E → Matrix κ η ℂ} {x : E}
    (hA : ∀ i j, AnalyticAt ℂ (fun z ↦ A z i j) x)
    (hB : ∀ i j, AnalyticAt ℂ (fun z ↦ B z i j) x) (i : ι) (j : η) :
    AnalyticAt ℂ (fun z ↦ (A z * B z) i j) x := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ (fun k _ ↦ (hA i k).mul (hB k j))

private theorem analyticAt_det_of_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : E → Matrix ι ι ℂ} {x : E}
    (hA : ∀ i j, AnalyticAt ℂ (fun z ↦ A z i j) x) :
    AnalyticAt ℂ (fun z ↦ (A z).det) x := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro e _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ (fun i _ ↦ hA (e i) i))

private theorem analyticAt_adjugate_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : E → Matrix ι ι ℂ} {x : E}
    (hA : ∀ i j, AnalyticAt ℂ (fun z ↦ A z i j) x) (i j : ι) :
    AnalyticAt ℂ (fun z ↦ (A z).adjugate i j) x := by
  simp only [Matrix.adjugate_apply]
  apply analyticAt_det_of_entries
  intro k l
  simp only [Matrix.updateRow_apply]
  split
  · exact analyticAt_const
  · exact hA k l

/-- Analyticity of the normalized row matrix from analytic entries of
the two frames and the plane columns. -/
theorem analyticAt_pieriRowCutMatrix_entry
    (e : Fin m ⊕ Fin d ≃ PieriOmittedRow n a) (c : Fin m ⊕ Unit ≃ Fin p)
    (F G : E → Matrix (Fin n) (Fin n) ℂ) (B : E → Matrix (Fin n) (Fin p) ℂ) (x : E)
    (hF : ∀ i j, AnalyticAt ℂ (fun z ↦ F z i j) x)
    (hG : ∀ i j, AnalyticAt ℂ (fun z ↦ G z i j) x)
    (hB : ∀ i j, AnalyticAt ℂ (fun z ↦ B z i j) x)
    (i : Fin m ⊕ Fin d) (j : Fin m ⊕ Unit) :
    AnalyticAt ℂ (fun z ↦ pieriRowCutMatrix e c (F z) (G z) (B z) i j) x :=
  analyticAt_mul_entry (analyticAt_mul_entry hG (analyticAt_adjugate_entry hF)) hB (e i).val (c j)

/-- Analyticity of the upper block determinant in the row chart. -/
theorem analyticAt_pieriRowCutPivotDet
    (M : E → Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Unit) ℂ) (x : E)
    (hM : ∀ i j, AnalyticAt ℂ (fun z ↦ M z i j) x) :
    AnalyticAt ℂ (fun z ↦ (M z).toBlocks₁₁.det) x :=
  analyticAt_det_of_entries (fun i j ↦ hM (.inl i) (.inl j))

/-- The vector of row cut equations is analytic in its matrix entries. -/
theorem analyticAt_pieriRowCutResidual
    (M : E → Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Unit) ℂ) (x : E)
    (hM : ∀ i j, AnalyticAt ℂ (fun z ↦ M z i j) x) :
    AnalyticAt ℂ (fun z ↦ pieriRowCutResidual (M z)) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  simp only [pieriRowCutResidual, rowResidualColumn, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct]
  refine ((analyticAt_pieriRowCutPivotDet M x hM).mul (hM (.inr i) (.inr ()))).sub ?_
  apply Finset.analyticAt_fun_sum
  intro j _
  refine (hM (.inr i) (.inl j)).mul (Finset.analyticAt_fun_sum _ (fun k _ ↦ ?_))
  exact (analyticAt_adjugate_entry (fun u v ↦ hM (.inl u) (.inl v)) j k).mul (hM (.inl k) (.inr ()))

end QtSelection.LR.Horn
