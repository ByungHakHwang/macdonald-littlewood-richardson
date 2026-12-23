import QtSelection.LR.Horn.Spectra.IrreducibleSeed
import QtSelection.LR.Horn.Spectra.SpectralContinuity

/-!
# Irreducible Hermitian outputs near the diagonal sum

The rational phase on the constant line starts at the identity. Every
nonzero parameter gives an irreducible pair for simple input spectra.
-/

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator Topology
open Filter

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private def seedEta (t : ℝ) : ℂ :=
  (((-2 * t ^ 2) / (1 + t ^ 2) : ℝ) : ℂ) + (((2 * t) / (1 + t ^ 2) : ℝ) : ℂ) * Complex.I

@[simp] private theorem seedEta_re (t : ℝ) : (seedEta t).re = (-2 * t ^ 2) / (1 + t ^ 2) := by
  simp only [seedEta, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

@[simp] private theorem seedEta_im (t : ℝ) : (seedEta t).im = (2 * t) / (1 + t ^ 2) := by
  simp only [seedEta, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]

@[simp] private theorem seedEta_zero : seedEta 0 = 0 := by simp [seedEta]

private theorem seedEta_norm_identity (t : ℝ) :
    seedEta t + star (seedEta t) + seedEta t * star (seedEta t) = 0 := by
  apply Complex.ext
  · simp [Complex.mul_re]
    have hDen : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  · simp [Complex.mul_im]
    ring

private theorem seedEta_im_ne_zero {t : ℝ} (ht : t ≠ 0) : (seedEta t).im ≠ 0 := by
  rw [seedEta_im]
  exact div_ne_zero (mul_ne_zero (by norm_num) ht) (by positivity)

private theorem continuous_seedEta : Continuous seedEta := by
  have hd : Continuous (fun t : ℝ ↦ 1 + t ^ 2) := continuous_const.add (continuous_id.pow 2)
  have hDen (t : ℝ) : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  have hRe : Continuous (fun t : ℝ ↦ (-2 * t ^ 2) / (1 + t ^ 2)) :=
    (continuous_const.mul (continuous_id.pow 2)).div hd hDen
  have hIm : Continuous (fun t : ℝ ↦ (2 * t) / (1 + t ^ 2)) :=
    (continuous_const.mul continuous_id).div hd hDen
  exact (Complex.continuous_ofReal.comp hRe).add
    ((Complex.continuous_ofReal.comp hIm).mul continuous_const)

private def seedUnitary {n : ℕ} (hn : 0 < n) (t : ℝ) : unitary (Square n) :=
  constantLineUnitary hn (seedEta t) (seedEta_norm_identity t)

private theorem continuous_seedUnitary_val {n : ℕ} (hn : 0 < n) :
    Continuous (fun t : ℝ ↦ (seedUnitary hn t).val) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun t : ℝ ↦ (constantLineUnitary hn (seedEta t) (seedEta_norm_identity t)).val i j)
  simp only [constantLineUnitary_apply]
  exact continuous_const.add (continuous_seedEta.mul continuous_const)

private theorem seedUnitary_zero_val {n : ℕ} (hn : 0 < n) : (seedUnitary hn 0).val = 1 := by
  ext i j
  simp [seedUnitary, constantLineUnitary_apply]

/-- Holding a simple diagonal first input fixed, perturb its simple diagonal
partner along a continuous, fixed-spectrum curve. Away from zero the pair
has no nonzero common traceless Hermitian commutant. -/
theorem exists_irreducible_matrix_curve_of_strictAnti {n : ℕ} (hn : 0 < n)
    {α β : Fin n → ℝ} (hα : StrictAnti α) (hβ : StrictAnti β) :
    ∃ (B : ℝ → Square n) (hB : ∀ t, (B t).IsHermitian),
      Continuous B ∧ B 0 = Matrix.diagonal (fun i ↦ (β i : ℂ)) ∧
      (∀ t, sortedSpectrum (hB t) = β) ∧
      ∀ t ≠ 0, ∀ T : tracelessHermitian n,
        Commute T.val (Matrix.diagonal fun i ↦ (α i : ℂ)) → Commute T.val (B t) → T = 0 := by
  let D := Matrix.diagonal fun i ↦ (β i : ℂ)
  let hD := isHermitian_diagonal_ofReal β
  let U := seedUnitary hn
  let B (t : ℝ) := Unitary.conjStarAlgAut ℂ _ (U t) D
  let hB (t : ℝ) : (B t).IsHermitian := isHermitian_unitary_conjugate hD (U t)
  have hU : Continuous (fun t : ℝ ↦ (U t).val) := continuous_seedUnitary_val hn
  refine ⟨B, hB, ?_, ?_, ?_, ?_⟩
  · change Continuous (fun t : ℝ ↦ Unitary.conjStarAlgAut ℂ _ (U t) D)
    simp only [Unitary.conjStarAlgAut_apply]
    exact (hU.mul continuous_const).mul hU.star
  · change Unitary.conjStarAlgAut ℂ _ (U 0) D = D
    rw [Unitary.conjStarAlgAut_apply]
    change (seedUnitary hn 0).val * D * star (seedUnitary hn 0).val = D
    rw [seedUnitary_zero_val, star_one, one_mul, mul_one]
  · intro t
    exact (sortedSpectrum_unitary_conjugate hD (U t)).trans (sortedSpectrum_diagonal β hβ.antitone)
  · intro t ht
    apply diagonal_pair_traceless_commutant_eq_zero_of_offdiag hn hα.injective
    intro i j hij
    exact offdiag_constantLineUnitary_conjugate_diagonal_nonzero hn _ (seedEta_norm_identity t)
      (seedEta_im_ne_zero ht) hβ.injective hij

/-- For simple input spectra, the diagonal sum is the initial point of a
continuous curve with locally realized ordered outputs at every positive time. -/
theorem exists_locally_realized_output_curve_of_strictAnti {n : ℕ} (hn : 0 < n)
    {α β : Fin n → ℝ} (hα : StrictAnti α) (hβ : StrictAnti β) :
    ∃ σ : ℝ → Fin n → ℝ, Continuous σ ∧ σ 0 = α + β ∧
      ∀ t > 0, HermitianSpectra α β (σ t) ∧
        ∀ᶠ s in 𝓝[{s | TraceCondition α β s}] (σ t), Antitone s → HermitianSpectra α β s := by
  obtain ⟨B, hB, hBc, hB₀, hBspec, hComm⟩ := exists_irreducible_matrix_curve_of_strictAnti hn hα hβ
  let A := Matrix.diagonal fun i ↦ (α i : ℂ)
  let hA : A.IsHermitian := isHermitian_diagonal_ofReal α
  let σ (t : ℝ) := sortedSpectrum (hA.add (hB t))
  have hAspec : sortedSpectrum hA = α := sortedSpectrum_diagonal α hα.antitone
  refine ⟨σ, ?_, ?_, ?_⟩
  · let F (t : ℝ) : selfAdjoint.submodule ℝ (Square n) := ⟨A + B t, hA.add (hB t)⟩
    have hF : Continuous F := (continuous_const.add hBc).subtype_mk _
    let G (M : selfAdjoint.submodule ℝ (Square n)) :=
      sortedSpectrum (show M.val.IsHermitian from M.property)
    have hG : Continuous G := continuous_sortedSpectrum (n := n)
    change Continuous (G ∘ F)
    exact hG.comp hF
  · have hSum : A + B 0 = Matrix.diagonal fun i ↦ ((α + β) i : ℂ) := by
      rw [hB₀]
      change Matrix.diagonal (fun i ↦ (α i : ℂ)) + Matrix.diagonal (fun i ↦ (β i : ℂ)) = _
      rw [Matrix.diagonal_add]
      congr 1
      funext i
      exact (Complex.ofReal_add _ _).symm
    have hab : Antitone (α + β) := fun _ _ h ↦ add_le_add (hα.antitone h) (hβ.antitone h)
    exact (sortedSpectrum_congr hSum (hA.add (hB 0)) _).trans (sortedSpectrum_diagonal _ hab)
  · intro t ht
    refine ⟨⟨A, B t, hA, hB t, hAspec, hBspec t, rfl⟩, ?_⟩
    have hE := eventually_hermitianSpectra_of_traceless_commutant hA (hB t)
      (hComm t ht.ne')
    rwa [hAspec, hBspec t] at hE

end QtSelection.LR.Horn
