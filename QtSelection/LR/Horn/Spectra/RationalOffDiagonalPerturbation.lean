import QtSelection.LR.Horn.Spectra.RationalSimpleSpectralApproximation

/-!
# Rational Hermitian approximation with nonzero off-diagonal entries

A positive rank-one perturbation avoids the finitely many forbidden
off-diagonal entries. Replacing the eigenvalues by nearby rational ones
preserves those nonzero entries.
-/

noncomputable section

open Filter
open scoped Topology Matrix ComplexOrder

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private def offDiagonalNonzero (n : ℕ) : Set (Square n) :=
  {B | ∀ ⦃i j : Fin n⦄, i ≠ j → B i j ≠ 0}

private theorem isOpen_offDiagonalNonzero (n : ℕ) : IsOpen (offDiagonalNonzero n) := by
  classical
  let D := {p : Fin n × Fin n // p.1 ≠ p.2}
  have hEq : offDiagonalNonzero n =
      ⋂ p : D, {B : Square n | B p.val.1 p.val.2 ≠ 0} := by
    ext B
    exact ⟨fun h ↦ Set.mem_iInter.mpr fun p ↦ h p.property,
      fun h i j hij ↦ Set.mem_iInter.mp h ⟨(i, j), hij⟩⟩
  rw [hEq]
  apply isOpen_iInter_of_finite
  intro p
  exact isOpen_compl_singleton.preimage
    ((continuous_apply p.val.2).comp (continuous_apply p.val.1))

private theorem exists_posSemidef_offDiagonalNonzero_in_nhds {n : ℕ}
    (B : Square n) (hB : B.PosSemidef) {U : Set (Square n)} (hU : U ∈ 𝓝 B) :
    ∃ C ∈ U, C.PosSemidef ∧ C ∈ offDiagonalNonzero n := by
  let J : Square n := Matrix.vecMulVec (fun _ : Fin n ↦ 1) (star (fun _ : Fin n ↦ 1))
  have hJ : J.PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  let C (t : ℝ) := B + t • J
  have hCont : Continuous C := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : C 0 = B := by simp [C]
  have hNear : C ⁻¹' U ∈ 𝓝 (0 : ℝ) := hCont.continuousAt (h0 ▸ hU)
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hNear
  let Bad := Set.range (fun p : Fin n × Fin n ↦ -(B p.1 p.2).re)
  have hFinite : Bad.Finite := Set.finite_range (fun p : Fin n × Fin n ↦ -(B p.1 p.2).re)
  have hDense : Dense Badᶜ := by
    simpa only [Set.sdiff_eq, Set.univ_inter] using
      (dense_univ : Dense (Set.univ : Set ℝ)).sdiff_finite hFinite
  have hIoo : Set.Ioo 0 ε ∈ 𝓝 (ε / 2) :=
    Ioo_mem_nhds (half_pos hε) (half_lt_self hε)
  obtain ⟨t, ht, htε⟩ := hDense.inter_nhds_nonempty hIoo
  have ht₀ : 0 < t := htε.1
  refine ⟨C t, hεU ?_, hB.add (hJ.smul ht₀.le), ?_⟩
  · change dist t 0 < ε
    simpa only [Real.dist_eq, sub_zero, abs_of_pos ht₀] using htε.2
  · intro i j _ hZero
    apply ht
    refine ⟨(i, j), ?_⟩
    have he := congrArg Complex.re hZero
    change (B i j + t • J i j).re = 0 at he
    simp only [J, Matrix.vecMulVec_apply, Pi.star_apply, star_one, mul_one, Complex.add_re,
      Complex.real_smul, mul_one, Complex.ofReal_re] at he
    linarith

/-- A positive semidefinite matrix has arbitrarily close positive
semidefinite approximations with rational spectrum and all off-diagonal
entries nonzero. -/
theorem exists_rational_posSemidef_offDiagonal_in_nhds {n : ℕ}
    (B : Square n) (hB : B.PosSemidef) {U : Set (Square n)} (hU : U ∈ 𝓝 B) :
    ∃ (B' : Square n) (hB' : B'.PosSemidef) (b : Fin n → ℚ),
      B' ∈ U ∧ (∀ ⦃i j : Fin n⦄, i ≠ j → B' i j ≠ 0) ∧
        sortedSpectrum hB'.isHermitian = fun i ↦ (b i : ℝ) := by
  obtain ⟨V, hVU, hV, hBV⟩ := mem_nhds_iff.mp hU
  obtain ⟨C, hCV, hC, hCOff⟩ := exists_posSemidef_offDiagonalNonzero_in_nhds B hB (hV.mem_nhds hBV)
  have hNear := (hV.inter (isOpen_offDiagonalNonzero n)).mem_nhds ⟨hCV, hCOff⟩
  obtain ⟨b, hb, hb₀, hbNear⟩ := exists_rational_conjugateSpectrum_in_nhds C hC hNear
  let b' (i : Fin n) := (b i : ℝ)
  let B' := conjugateSpectrum b' hC.isHermitian.eigenvectorUnitary
  have hHerm : B'.IsHermitian := conjugateSpectrum_isHermitian _ _
  have hSpec : sortedSpectrum hHerm = b' := sortedSpectrum_conjugateSpectrum b'
    (fun i j hij ↦ Rat.cast_le.mpr (hb hij)) _
  have hB' : B'.PosSemidef := (posSemidef_iff_sortedSpectrum_nonneg hHerm).mpr
    (hSpec ▸ fun i ↦ Rat.cast_nonneg.mpr (hb₀ i))
  exact ⟨B', hB', b, hVU hbNear.1, hbNear.2, hSpec⟩

end QtSelection.LR.Horn
