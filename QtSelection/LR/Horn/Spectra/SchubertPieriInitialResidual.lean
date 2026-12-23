import QtSelection.LR.Horn.Spectra.SchubertPieriRowResidualChart
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The central row residual in the initial Pieri chart

Reading the fixed omitted rows in the original flag gives a scalar
identity block on the retained columns. The residual therefore reads
the one changed column at the old pivot and at the other omitted rows.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p m d a : ℕ}

private theorem permMatrix_mul_rectangular_apply (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin p) ℂ) (i : Fin n) (j : Fin p) :
    (σ.permMatrix ℂ * A) i j = A (σ i) j := by
  calc
    _ = ((σ.permMatrix ℂ * A) *ᵥ Pi.single j 1) i := by
      exact (congrFun (Matrix.mulVec_single_one (σ.permMatrix ℂ * A) j) i).symm
    _ = _ := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.permMatrix_mulVec]
      rfl

/-- At the central permuted frame the augmented row equations are
the entries of the changed column, up to a common determinant factor. -/
theorem pieri_initial_row_residual_at_permutedFrame
    (e : Fin m ⊕ Fin d ≃ PieriOmittedRow n a) (c : Fin m ⊕ Unit ≃ Fin p)
    (σ : Equiv.Perm (Fin n)) (F : Matrix (Fin n) (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin p) ℂ) (t : Fin p → Fin n)
    (hPivot : A.submatrix t id = 1)
    (hAlign : ∀ i : Fin m, σ (e (.inl i)).val = t (c (.inl i))) :
    let M := pieriRowCutMatrix e c F (σ.permMatrix ℂ * F) A
    M.toBlocks₁₁.det = F.det ^ m ∧
      pieriRowCutResidual M =
        F.det ^ (m+1) • (fun i ↦ A (σ (e (.inr i)).val) (c (.inr ()))) := by
  dsimp only
  let M := pieriRowCutMatrix e c F (σ.permMatrix ℂ * F) A
  have hTransport : (σ.permMatrix ℂ * F) * F.adjugate * A = F.det • (σ.permMatrix ℂ * A) := by
    rw [Matrix.mul_assoc (σ.permMatrix ℂ) F, Matrix.mul_adjugate, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul]
  have hEntry (i : Fin m ⊕ Fin d) (j : Fin m ⊕ Unit) :
      M i j = F.det • A (σ (e i).val) (c j) := by
    change ((σ.permMatrix ℂ * F) * F.adjugate * A) (e i).val (c j) = _
    rw [hTransport, Matrix.smul_apply, permMatrix_mul_rectangular_apply]
  have hTopEntry (i : Fin m) (j : Fin m ⊕ Unit) :
      M (.inl i) j = F.det • (1 : Matrix (Fin p) (Fin p) ℂ) (c (.inl i)) (c j) := by
    rw [hEntry, hAlign i]
    exact congrArg (F.det • ·) (congrFun (congrFun hPivot (c (.inl i))) (c j))
  have hTop : M.toBlocks₁₁ = F.det • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext i j
    change M (.inl i) (.inl j) = F.det • (1 : Matrix (Fin m) (Fin m) ℂ) i j
    rw [hTopEntry]
    by_cases hij : i = j
    · subst j
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
    · have h := fun he ↦ hij (Sum.inl.inj (c.injective he))
      rw [Matrix.one_apply_ne h, Matrix.one_apply_ne hij]
  have hTopRight : (M.toBlocks₁₂ · ()) = 0 := by
    funext i
    change M (.inl i) (.inr ()) = 0
    have hNe : c (.inl i) ≠ c (.inr ()) := by
      intro h
      have he : (Sum.inl i : Fin m ⊕ Unit) = .inr () := c.injective h
      cases he
    rw [hTopEntry, Matrix.one_apply_ne hNe, smul_zero]
  have hDet : M.toBlocks₁₁.det = F.det ^ m := by
    rw [hTop, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  refine ⟨hDet,?_⟩
  rw [pieriRowCutResidual, rowResidualColumn, hDet, hTopRight, Matrix.mulVec_zero,
    Matrix.mulVec_zero, sub_zero]
  funext i
  change F.det ^ m * M (.inr i) (.inr ()) = F.det ^ (m+1) * A (σ (e (.inr i)).val) (c (.inr ()))
  rw [hEntry, smul_eq_mul, pow_succ, mul_assoc]

end QtSelection.LR.Horn
