import QtSelection.LR.Horn.Spectra

/-! # Scalar shifts of sorted Hermitian spectra -/

namespace QtSelection.LR.Horn

open Matrix
open scoped Matrix

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}

theorem isHermitian_scalar_ofReal (c : ℝ) :
    ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).IsHermitian :=
  Matrix.isHermitian_one.smul (by simp [isSelfAdjoint_iff])

/-- Adding a real scalar multiple of the identity shifts each eigenvalue
by exactly that scalar. -/
theorem sortedSpectrum_add_scalar (hA : A.IsHermitian) (c : ℝ) :
    sortedSpectrum (hA.add (isHermitian_scalar_ofReal c)) = fun i ↦ sortedSpectrum hA i + c := by
  let d : Fin n → ℝ := fun i ↦ hA.eigenvalues i + c
  let sorted : Fin n → ℝ := fun i ↦ sortedSpectrum hA i + c
  have hd : d = sorted ∘ (spectrumIndex n).symm := by
    funext i
    simp only [d, sorted, sortedSpectrum_eq_comp, Function.comp_apply, Equiv.apply_symm_apply]
  have hConj : A + (c : ℂ) • 1 =
      Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary (Matrix.diagonal fun i ↦ (d i : ℂ)) := by
    have hD : Matrix.diagonal (fun i ↦ (d i : ℂ)) =
        Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) + (c : ℂ) • 1 := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [d]
      · simp [d, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [hD, map_add, map_smul, map_one]
    exact congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M + (c : ℂ) • 1) hA.spectral_theorem
  have hPoly : (A + (c : ℂ) • 1).charpoly =
      (Matrix.diagonal fun i ↦ (sorted i : ℂ)).charpoly := by
    rw [hConj, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc]
    simp only [Unitary.coe_star_mul_self, one_mul, Matrix.charpoly_diagonal, hd]
    exact Equiv.prod_comp (spectrumIndex n).symm (fun i ↦ Polynomial.X - Polynomial.C (sorted i : ℂ))
  exact (sortedSpectrum_eq_of_charpoly_eq _ (isHermitian_diagonal_ofReal sorted) hPoly).trans
    (sortedSpectrum_diagonal sorted (fun i j hij ↦ by
      simpa [sorted, add_comm] using add_le_add_right (sortedSpectrum_antitone hA hij) c))

/-- Shifting the inputs by real scalars shifts their sum by the sum of the scalars. -/
theorem hermitianSpectra_add_scalars {n : ℕ} {α β γ : Fin n → ℝ}
    (h : HermitianSpectra α β γ) (a b : ℝ) :
    HermitianSpectra (fun i ↦ α i + a) (fun i ↦ β i + b) (fun i ↦ γ i + (a + b)) := by
  obtain ⟨A, B, hA, hB, hα, hβ, hγ⟩ := h
  let hA' := hA.add (isHermitian_scalar_ofReal a)
  let hB' := hB.add (isHermitian_scalar_ofReal b)
  refine ⟨_, _, hA', hB', ?_, ?_, ?_⟩
  · rw [sortedSpectrum_add_scalar hA a, hα]
  · rw [sortedSpectrum_add_scalar hB b, hβ]
  · have he : (A + (a : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) + (B + (b : ℂ) • 1) =
        (A + B) + ((a + b : ℝ) : ℂ) • 1 := by
      rw [Complex.ofReal_add, add_smul]
      abel
    rw [sortedSpectrum_congr he (hA'.add hB') ((hA.add hB).add
      (isHermitian_scalar_ofReal (a + b))), sortedSpectrum_add_scalar (hA.add hB) (a + b), hγ]

end QtSelection.LR.Horn
