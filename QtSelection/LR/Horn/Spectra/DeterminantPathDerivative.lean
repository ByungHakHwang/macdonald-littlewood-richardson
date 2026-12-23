import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Derivative of the determinant at the identity

In the Leibniz expansion a nonidentity permutation has at least two
off-diagonal factors. It contributes no first derivative at the identity.
-/

noncomputable section

open Matrix

namespace QtSelection.LR.Horn

private theorem Equiv.Perm.exists_moved_ne {n : Type*} (σ : Equiv.Perm n) (hσ : σ ≠ 1)
    (i : n) : ∃ j, j ≠ i ∧ σ j ≠ j := by
  by_contra! h
  apply hσ
  ext j
  by_cases hj : j = i
  · subst j
    by_contra hi
    exact hi (σ.injective (h (σ i) hi))
  · exact h j hj

/-- A differentiable matrix path through the identity has determinant
derivative equal to the trace of the entrywise derivative. -/
theorem hasDerivAt_det_of_matrixPath_at_one {n 𝕜 A : Type*} [Fintype n] [DecidableEq n]
    [NontriviallyNormedField 𝕜] [NormedCommRing A] [NormedAlgebra 𝕜 A]
    {m : 𝕜 → Matrix n n A} {D : Matrix n n A} {t₀ : 𝕜} (hOne : m t₀ = 1)
    (h : ∀ i j, HasDerivAt (fun t ↦ m t i j) (D i j) t₀) :
    HasDerivAt (fun t ↦ (m t).det) D.trace t₀ := by
  classical
  let a (σ : Equiv.Perm n) :=
    (Equiv.Perm.sign σ : ℤ) • ∑ i, (∏ j ∈ Finset.univ.erase i, m t₀ (σ j) j) • D (σ i) i
  have hTerm (σ : Equiv.Perm n) :
      HasDerivAt (fun t ↦ (Equiv.Perm.sign σ : ℤ) • ∏ i, m t (σ i) i) (a σ) t₀ :=
    (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ ↦ h (σ i) i)).const_smul
      (Equiv.Perm.sign σ : ℤ)
  have hCoeff : (∑ σ, a σ) = D.trace := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm n)]
    · have hDiag (j : n) : m t₀ j j = 1 := by rw [hOne, Matrix.one_apply_eq]
      change (Equiv.Perm.sign (1 : Equiv.Perm n) : ℤ) •
        (∑ i, (∏ j ∈ Finset.univ.erase i, m t₀ j j) • D i i) = D.trace
      simp [hDiag, Matrix.trace]
    · intro σ _ hσ
      unfold a
      suffices hw : (∑ i, (∏ j ∈ Finset.univ.erase i, m t₀ (σ j) j) • D (σ i) i) = 0 by
        rw [hw, smul_zero]
      apply Finset.sum_eq_zero
      intro i _
      obtain ⟨j, hji, hw⟩ := Equiv.Perm.exists_moved_ne σ hσ i
      have hP : (∏ k ∈ Finset.univ.erase i, m t₀ (σ k) k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
          (by rw [hOne]; exact Matrix.one_apply_ne hw)
      rw [hP, zero_smul]
    · simp
  have hSum := HasDerivAt.fun_sum (u := Finset.univ) fun σ _ ↦ hTerm σ
  rw [hCoeff] at hSum
  simpa only [Matrix.det_apply, Units.smul_def] using hSum

end QtSelection.LR.Horn
