import QtSelection.LR.Horn.Spectra.SchubertPieriRowResidualGraphLine

/-!
# Further linear equations on the normalized pencil line

On a block chart the candidate pencil line has a polynomial
representative. Extra omitted row equations can be evaluated on that
one vector, retaining analytic equations for nonterminal stages.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {m d : ℕ}

open scoped Matrix

/-- Clear the invertible block determinant from the canonical graph vector. -/
def pieriRowCutPolynomialKernelVector (M : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Unit) ℂ) :
    Fin m ⊕ Unit → ℂ :=
  Sum.elim (-(M.toBlocks₁₁.cramer (M.toBlocks₁₂ · ()))) (fun _ ↦ M.toBlocks₁₁.det)

theorem pieriRowCutPolynomialKernelVector_eq_smul (M : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Unit) ℂ)
    (hA : M.toBlocks₁₁.det ≠ 0) :
    pieriRowCutPolynomialKernelVector M = M.toBlocks₁₁.det • pieriRowCutKernelVector M := by
  funext i
  rcases i with i | i
  · change -M.toBlocks₁₁.cramer (M.toBlocks₁₂ · ()) i =
      (M.toBlocks₁₁.det • (-(M.toBlocks₁₁⁻¹ *ᵥ (M.toBlocks₁₂ · ())))) i
    rw [smul_neg, Matrix.det_smul_inv_mulVec_eq_cramer _ _ (isUnit_iff_ne_zero.mpr hA)]
    rfl
  · cases i
    simp [pieriRowCutPolynomialKernelVector, pieriRowCutKernelVector_last]

/-- At the normalized successor the polynomial graph line is the
changed column, even with further equations in the lower block. -/
theorem pieriRowCutPolynomialKernelVector_eq_single_of_normalized
    (M : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Unit) ℂ)
    (hA : M.toBlocks₁₁ = 1) (hb : (M.toBlocks₁₂ · ()) = 0) :
    pieriRowCutPolynomialKernelVector M = Pi.single (.inr ()) 1 := by
  have hDet : M.toBlocks₁₁.det ≠ 0 := by rw [hA, Matrix.det_one]; exact one_ne_zero
  rw [pieriRowCutPolynomialKernelVector_eq_smul M hDet, hA, Matrix.det_one, one_smul]
  funext i
  rcases i with i | i
  · simp [pieriRowCutKernelVector, hb]
  · cases i
    simp [pieriRowCutKernelVector_last]

/-- One nonzero kernel vector satisfying the extra linear equations
exists exactly when the row residual vanishes and the extra equations
hold on the polynomial graph vector. -/
theorem exists_ne_zero_pieriRowCutKernel_and_extra_iff
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (M : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Unit) ℂ) (hA : M.toBlocks₁₁.det ≠ 0)
    (Q : (Fin m ⊕ Unit → ℂ) →ₗ[ℂ] E) :
    (∃ v : Fin m ⊕ Unit → ℂ, v ≠ 0 ∧ M *ᵥ v = 0 ∧ Q v = 0) ↔
      pieriRowCutResidual M = 0 ∧ Q (pieriRowCutPolynomialKernelVector M) = 0 := by
  constructor
  · rintro ⟨v,hv,hMv,hQv⟩
    have hRes := (exists_ne_zero_mulVec_eq_zero_iff_pieriRowCutResidual M hA).mp ⟨v,hv,hMv⟩
    have hV := (pieriRowCutMatrix_mulVec_eq_zero_iff_smul_kernelVector M hA hRes v).mp hMv
    have hCoefficient : v (.inr ()) ≠ 0 := by
      intro h
      apply hv
      simpa only [h,zero_smul] using hV
    have hQ := congrArg Q hV
    rw [map_smul, hQv, eq_comm, smul_eq_zero] at hQ
    rw [pieriRowCutPolynomialKernelVector_eq_smul M hA, map_smul, hQ.resolve_left hCoefficient, smul_zero]
    exact ⟨hRes,rfl⟩
  · rintro ⟨hRes,hQ⟩
    refine ⟨pieriRowCutPolynomialKernelVector M, ?_, ?_, hQ⟩
    · intro h
      exact hA (congrFun h (.inr ()))
    · rw [pieriRowCutPolynomialKernelVector_eq_smul M hA, Matrix.mulVec_smul,
        pieriRowCutMatrix_mulVec_kernelVector_eq_zero M hA hRes, smul_zero]

/-- The graph vector with cleared denominator is analytic wherever
the original matrix entries are analytic. -/
theorem analyticAt_pieriRowCutPolynomialKernelVector
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : E → Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Unit) ℂ) (x : E)
    (hM : ∀ i j, AnalyticAt ℂ (fun z ↦ M z i j) x) :
    AnalyticAt ℂ (fun z ↦ pieriRowCutPolynomialKernelVector (M z)) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  rcases i with i | i
  · change AnalyticAt ℂ (fun z ↦ -((M z).toBlocks₁₁.cramer ((M z).toBlocks₁₂ · ()) i)) x
    apply AnalyticAt.neg
    simp only [Matrix.cramer_apply, Matrix.det_apply']
    apply Finset.analyticAt_fun_sum
    intro e _
    apply analyticAt_const.mul
    apply Finset.analyticAt_fun_prod
    intro k _
    simp only [Matrix.updateCol_apply]
    split
    · exact hM (.inl (e k)) (.inr ())
    · exact hM (.inl (e k)) (.inl k)
  · exact analyticAt_pieriRowCutPivotDet M x hM

end QtSelection.LR.Horn
