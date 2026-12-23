import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinants with selected replacement columns
-/

namespace QtSelection.Algebra

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- If unselected columns are standard vectors and the selected square
block is diagonal, the determinant is the product of the diagonal entries. -/
theorem det_eq_prod_diag_of_selected_columns (M : Matrix ι ι R) (selected : Set ι)
    (hUnselected : ∀ i j, j ∉ selected → i ≠ j → M i j = 0)
    (hSelected : ∀ i j, i ∈ selected → j ∈ selected → i ≠ j → M i j = 0) :
    M.det = ∏ i, M i i := by
  classical
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp
  · intro σ _ hσ
    suffices h : ∃ j, M (σ j) j = 0 by
      obtain ⟨j, hj⟩ := h
      have he : (∏ i, M (σ i) i) = 0 :=
        Finset.prod_eq_zero (f := fun i ↦ M (σ i) i) (Finset.mem_univ j) hj
      rw [he, smul_zero]
    by_cases h : ∀ j, j ∉ selected → σ j = j
    · have hNonfixed : ∃ j, σ j ≠ j := by
        by_contra! he
        exact hσ (Equiv.ext he)
      obtain ⟨j, hj⟩ := hNonfixed
      have hSome : j ∈ selected := by
        by_contra hjNot
        exact hj (h j hjNot)
      have hImage : σ j ∈ selected := by
        by_contra hjNot
        have he : σ (σ j) = σ j := h (σ j) hjNot
        exact hj (σ.injective he)
      exact ⟨j, hSelected (σ j) j hImage hSome hj⟩
    · push Not at h
      obtain ⟨j, hj, hne⟩ := h
      exact ⟨j, hUnselected (σ j) j hj hne⟩
  · simp

end QtSelection.Algebra
