import QtSelection.LR.Horn.Spectra.SchubertRowResidual
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Polynomial equations for the residual row column

Clearing the one pivot determinant expresses the rectangular row
incidence by a vector of polynomial equations in the frame entries.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {m d : ℕ}

/-- The Schur residual column with its denominator cleared. -/
def rowResidualColumn {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin m) R)
    (b : Fin m → R) (C : Matrix (Fin d) (Fin m) R) (v : Fin d → R) : Fin d → R :=
  A.det • v - C *ᵥ (A.adjugate *ᵥ b)

private def columnLinearMap {k : Type*} [Field k] {a : ℕ} (v : Fin a → k) : k →ₗ[k] (Fin a → k) :=
  (LinearMap.id : k →ₗ[k] k).smulRight v

/-- On the locus of an invertible pivot block, the polynomial residual
cuts out exactly the nontrivial-kernel incidence. -/
theorem exists_ne_zero_rowKernel_iff_residualColumn_eq_zero {k : Type*} [Field k]
    (A : Matrix (Fin m) (Fin m) k) (hA : A.det ≠ 0) (b : Fin m → k)
    (C : Matrix (Fin d) (Fin m) k) (v : Fin d → k) :
    (∃ z : (Fin m → k) × k, z ≠ 0 ∧ A *ᵥ z.1 + z.2 • b = 0 ∧ C *ᵥ z.1 + z.2 • v = 0) ↔
      rowResidualColumn A b C v = 0 := by
  let e := LinearEquiv.ofInjectiveEndo A.mulVecLin (Matrix.mulVec_injective_of_det_ne_zero hA)
  have hInv (y : Fin m → k) : e.symm y = A⁻¹ *ᵥ y := by
    apply e.injective
    rw [e.apply_symm_apply]
    change y = A *ᵥ (A⁻¹ *ᵥ y)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec]
  let M := corankOneBlockMap e (columnLinearMap b) C.mulVecLin (columnLinearMap v)
  have hNontrivial : (∃ z : (Fin m → k) × k, z ≠ 0 ∧ A *ᵥ z.1 + z.2 • b = 0 ∧ C *ᵥ z.1 + z.2 • v = 0) ↔
      LinearMap.ker M ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    constructor
    · rintro ⟨z, hn, h₁, h₂⟩
      exact ⟨z, LinearMap.mem_ker.mpr (Prod.ext h₁ h₂), hn⟩
    · rintro ⟨z, h, hn⟩
      have hZ : (A *ᵥ z.1 + z.2 • b, C *ᵥ z.1 + z.2 • v) = (0,0) := LinearMap.mem_ker.mp h
      exact ⟨z, hn, congrArg Prod.fst hZ, congrArg Prod.snd hZ⟩
  rw [hNontrivial, ker_corankOneBlockMap_ne_bot_iff]
  have hResidual : corankOneResidual e (columnLinearMap b) C.mulVecLin (columnLinearMap v) 1 =
      v - C *ᵥ (A⁻¹ *ᵥ b) := by
    change (1 : k) • v - C *ᵥ e.symm ((1 : k) • b) = _
    rw [one_smul, one_smul, hInv]
  rw [hResidual]
  have hAdj : A.det • A⁻¹ = A.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hA, one_smul]
  have hMultiply : A.det • (v - C *ᵥ (A⁻¹ *ᵥ b)) = rowResidualColumn A b C v := by
    rw [rowResidualColumn, smul_sub, ← Matrix.mulVec_smul, ← Matrix.smul_mulVec, hAdj]
  rw [← hMultiply, smul_eq_zero]
  exact ⟨Or.inr, fun h ↦ h.resolve_left hA⟩

end QtSelection.LR.Horn
