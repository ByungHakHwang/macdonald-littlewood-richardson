import QtSelection.LR.Horn.Spectra

/-!
# Extending a Hermitian realization by a scalar block

A common eigenvalue line can be inserted at different sorted positions in
the two inputs and the output. The characteristic polynomial verifies that
the block construction has exactly the required ordered spectra.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n : ℕ}

/-- The characteristic polynomial factors in the decreasing eigenvalue order. -/
theorem charpoly_eq_prod_sortedSpectrum {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (sortedSpectrum hA i : ℂ)) := by
  rw [hA.charpoly_eq, sortedSpectrum_eq_comp]
  exact (Equiv.prod_comp (spectrumIndex n)
    (fun i ↦ Polynomial.X - Polynomial.C (hA.eigenvalues i : ℂ))).symm

/-- The spectrum of a Hermitian direct sum is any decreasing interleaving
of the two block spectra. -/
theorem sortedSpectrum_directSum {p q : ℕ}
    {A : Matrix (Fin p) (Fin p) ℂ} {B : Matrix (Fin q) (Fin q) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (s : Fin (p+q) → ℝ) (hs : Antitone s) (e : Fin p ⊕ Fin q ≃ Fin (p+q))
    (ha : sortedSpectrum hA = fun i ↦ s (e (.inl i)))
    (hb : sortedSpectrum hB = fun i ↦ s (e (.inr i))) :
    let C := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)
    let hC : C.IsHermitian := (Matrix.isHermitian_fromBlocks_iff.mpr
      ⟨hA, Matrix.conjTranspose_zero, Matrix.conjTranspose_zero, hB⟩).submatrix _
    sortedSpectrum hC = s := by
  let C := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)
  have hc : C.IsHermitian := (Matrix.isHermitian_fromBlocks_iff.mpr
    ⟨hA, Matrix.conjTranspose_zero, Matrix.conjTranspose_zero, hB⟩).submatrix _
  have he : C.charpoly = (Matrix.diagonal (fun i ↦ (s i : ℂ))).charpoly := by
    change (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)).charpoly = _
    rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂,
        charpoly_eq_prod_sortedSpectrum hA, charpoly_eq_prod_sortedSpectrum hB, ha, hb,
        Matrix.charpoly_diagonal, ← e.prod_comp (fun i ↦ Polynomial.X - Polynomial.C (s i : ℂ)),
        Fintype.prod_sum_type]
  exact (sortedSpectrum_eq_of_charpoly_eq hc (isHermitian_diagonal_ofReal s) he).trans
    (sortedSpectrum_diagonal s hs)

end QtSelection.LR.Horn
