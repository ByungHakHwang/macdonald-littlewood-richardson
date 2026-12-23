import QtSelection.LR.Horn.Spectra.SchubertPieriRowResidualGap

/-!
# The kernel line in the row residual chart

The invertible square block determines a canonical kernel vector with
last coordinate equal to one. On the residual locus this vector spans
the full kernel and can be used in the gap transversality test.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {m d : ℕ}

/-- The solution of the upper pivot equations with last coordinate one. -/
def pieriRowCutKernelVector (M : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Unit) ℂ) : Fin m ⊕ Unit → ℂ :=
  Sum.elim (-(M.toBlocks₁₁⁻¹ *ᵥ (M.toBlocks₁₂ · ()))) (fun _ ↦ 1)

theorem pieriRowCutKernelVector_last (M : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Unit) ℂ) :
    pieriRowCutKernelVector M (.inr ()) = 1 := rfl

private theorem pieriRowCutKernelVector_top
    (M : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Unit) ℂ) (hA : M.toBlocks₁₁.det ≠ 0) :
    M.toBlocks₁₁ *ᵥ (pieriRowCutKernelVector M ∘ Sum.inl) = -(M.toBlocks₁₂ · ()) := by
  change M.toBlocks₁₁ *ᵥ (-(M.toBlocks₁₁⁻¹ *ᵥ (M.toBlocks₁₂ · ()))) = _
  rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),
    Matrix.one_mulVec]

theorem pieriRowCutMatrix_mulVec_kernelVector_eq_zero
    (M : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Unit) ℂ) (hA : M.toBlocks₁₁.det ≠ 0)
    (hRes : pieriRowCutResidual M = 0) :
    M *ᵥ pieriRowCutKernelVector M = 0 := by
  let u := pieriRowCutKernelVector M ∘ Sum.inl
  have hTop : M.toBlocks₁₁ *ᵥ u + (M.toBlocks₁₂ · ()) = 0 := by
    rw [pieriRowCutKernelVector_top M hA, neg_add_cancel]
  rw [pieriRowCutResidual, rowResidualColumn_eq_at_kernelVector _ _ _ _ u,
    hTop, Matrix.mulVec_zero, sub_zero, smul_eq_zero] at hRes
  have hBottom := hRes.resolve_left hA
  change M *ᵥ Sum.elim u (fun _ ↦ 1) = 0
  rw [pieriRowCutMatrix_mulVec_appendOne, hTop, hBottom]
  funext i
  cases i <;> rfl

/-- On the residual locus every kernel vector is a multiple of the
canonical graph vector, with multiplier given by its last coordinate. -/
theorem pieriRowCutMatrix_mulVec_eq_zero_iff_smul_kernelVector
    (M : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Unit) ℂ) (hA : M.toBlocks₁₁.det ≠ 0)
    (hRes : pieriRowCutResidual M = 0) (x : Fin m ⊕ Unit → ℂ) :
    M *ᵥ x = 0 ↔ x = x (.inr ()) • pieriRowCutKernelVector M := by
  constructor
  · intro hx
    have hBlock : M *ᵥ x =
        Sum.elim (M.toBlocks₁₁ *ᵥ (x ∘ Sum.inl) + x (.inr ()) • (M.toBlocks₁₂ · ()))
          (M.toBlocks₂₁ *ᵥ (x ∘ Sum.inl) + x (.inr ()) • (M.toBlocks₂₂ · ())) := by
      funext i
      rcases i with i | i
      · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
          mul_comm]
      · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
          mul_comm]
    rw [hBlock] at hx
    have hTop : M.toBlocks₁₁ *ᵥ (x ∘ Sum.inl) + x (.inr ()) • (M.toBlocks₁₂ · ()) = 0 :=
      funext (fun i ↦ congrFun hx (.inl i))
    have hFirst : x ∘ Sum.inl = x (.inr ()) • (pieriRowCutKernelVector M ∘ Sum.inl) := by
      apply Matrix.mulVec_injective_of_det_ne_zero hA
      rw [Matrix.mulVec_smul, pieriRowCutKernelVector_top M hA, smul_neg, ← add_eq_zero_iff_eq_neg]
      exact hTop
    funext i
    rcases i with i | i
    · exact congrFun hFirst i
    · cases i
      simp [pieriRowCutKernelVector_last]
  · intro hx
    calc
      M *ᵥ x = M *ᵥ (x (.inr ()) • pieriRowCutKernelVector M) :=
        congrArg (M *ᵥ ·) hx
      _ = 0 := by
        rw [Matrix.mulVec_smul, pieriRowCutMatrix_mulVec_kernelVector_eq_zero M hA hRes, smul_zero]

end QtSelection.LR.Horn
