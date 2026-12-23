import QtSelection.LR.Horn.Spectra.CyclicPluckerFlag

/-!
# The diagonal action on repeated Plücker coordinates

For a diagonal matrix the eigenvalue of a coordinate is a product of
the diagonal entries at the selected rows, repeated over the factors.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {m : Type*} [LinearOrder m]

/-- A compound matrix of a diagonal matrix is diagonal with eigenvalues
the products over its chosen row sets. -/
theorem pluckerCompoundMatrix_diagonal (r : ℕ) (u : m → ℂ) :
    pluckerCompoundMatrix r (Matrix.diagonal u) = Matrix.diagonal fun s ↦
      ∏ i : Fin r, u (Set.powersetCard.ofFinEmbEquiv.symm s i) := by
  ext s t
  by_cases h : s = t
  · subst t
    let e := Set.powersetCard.ofFinEmbEquiv.symm s
    have hSub : (Matrix.diagonal u).submatrix e e = Matrix.diagonal (fun i ↦ u (e i)) := by
      ext i j
      by_cases he : i = j
      · subst j
        simp
      · rw [Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ (e.injective.ne he), Matrix.diagonal_apply_ne _ he]
    rw [pluckerCompoundMatrix, Matrix.of_apply, Matrix.diagonal_apply_eq]
    change ((Matrix.diagonal u).submatrix e e).det = _
    rw [hSub, Matrix.det_diagonal]
  · rw [pluckerCompoundMatrix, Matrix.of_apply, Matrix.diagonal_apply_ne _ h]
    obtain ⟨x, hxs, hxt⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne s t).mp h
    rw [← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem] at hxs hxt
    obtain ⟨i, rfl⟩ := hxs
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ ?_
    exact Matrix.diagonal_apply_ne _ (fun he ↦ hxt ⟨j, he.symm⟩)

variable {ι : Type*} [Fintype ι]

/-- The diagonal eigenvalue of a repeated flag coordinate. -/
def flagTensorDiagonalWeight (r N : ι → ℕ) (u : m → ℂ) (x : PluckerTensorIndex m r N) : ℂ :=
  ∏ p : Σ s, Fin (N s), ∏ i : Fin (r p.1), u (Set.powersetCard.ofFinEmbEquiv.symm (x p) i)

theorem pluckerTensorMatrix_diagonal (r N : ι → ℕ) (u : m → ℂ) :
    pluckerTensorMatrix r N (Matrix.diagonal u) = Matrix.diagonal (flagTensorDiagonalWeight r N u) := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp only [pluckerTensorMatrix, Matrix.of_apply, pluckerCompoundMatrix_diagonal,
      Matrix.diagonal_apply_eq, flagTensorDiagonalWeight]
  · rw [pluckerTensorMatrix, Matrix.of_apply, Matrix.diagonal_apply_ne _ h]
    obtain ⟨p,hp⟩ : ∃ p, x p ≠ y p := by
      by_contra! he
      exact h (funext he)
    apply Finset.prod_eq_zero (Finset.mem_univ p)
    rw [pluckerCompoundMatrix_diagonal, Matrix.diagonal_apply_ne _ hp]

end QtSelection.LR.Horn
