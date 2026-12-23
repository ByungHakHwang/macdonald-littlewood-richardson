import QtSelection.LR.Horn.Spectra

/-!
# Reversal and cyclic symmetry of Hermitian realizations
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}

/-- Negating a Hermitian matrix reverses its decreasing eigenvalue list. -/
theorem sortedSpectrum_neg_rev (hA : A.IsHermitian) :
    sortedSpectrum hA.neg = fun i ↦ -sortedSpectrum hA i.rev := by
  let d : Fin n → ℝ := fun i ↦ -hA.eigenvalues i
  let q : Fin n → ℝ := fun i ↦ -sortedSpectrum hA i.rev
  let p : Fin n ≃ Fin n := (spectrumIndex n).symm.trans Fin.revPerm
  have hd : d = q ∘ p := by
    funext i
    simp [d, q, p, sortedSpectrum_eq_comp, Fin.revPerm]
  have hConj : -A =
      Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary (Matrix.diagonal fun i ↦ (d i : ℂ)) := by
    have hD : Matrix.diagonal (fun i ↦ (d i : ℂ)) =
        -(Matrix.diagonal fun i ↦ (hA.eigenvalues i : ℂ)) := by
      rw [Matrix.diagonal_neg]
      congr 1
      funext i
      exact Complex.ofReal_neg _
    rw [hD, map_neg]
    exact congrArg Neg.neg hA.spectral_theorem
  have hPoly : (-A).charpoly = (Matrix.diagonal fun i ↦ (q i : ℂ)).charpoly := by
    rw [hConj, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc]
    simp only [Unitary.coe_star_mul_self, one_mul, Matrix.charpoly_diagonal, hd]
    exact Equiv.prod_comp p (fun i ↦ Polynomial.X - Polynomial.C (q i : ℂ))
  exact (sortedSpectrum_eq_of_charpoly_eq _ (isHermitian_diagonal_ofReal q) hPoly).trans
    (sortedSpectrum_diagonal q (fun i j hij ↦
      neg_le_neg (sortedSpectrum_antitone hA (Fin.rev_le_rev.mpr hij))))

end QtSelection.LR.Horn
