import QtSelection.LR.Horn.Spectra.IrreducibleSeed
import QtSelection.LR.Horn.Spectra.UniformCommutant

/-!
# An irreducible realization for simple positive block spectra
-/

noncomputable section

open scoped Matrix Topology ComplexOrder
open Filter

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private theorem entry_eq_zero_of_isolated_diagonal {n : ℕ} {T : Square n} {s : Fin n → ℝ}
    (h : Commute T (Matrix.diagonal fun k ↦ (s k : ℂ)))
    {i j : Fin n} (hne : s i ≠ s j) : T i j = 0 := by
  have he := congrFun (congrFun h.eq i) j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
  have hf : T i j * ((s j : ℂ) - (s i : ℂ)) = 0 := by
    rw [mul_sub, he, mul_comm (T i j), sub_self]
  exact (mul_eq_zero.mp hf).resolve_right
    (sub_ne_zero.mpr (fun hz ↦ hne (Complex.ofReal_injective hz.symm)))

private theorem padSpectrum_isolated {p q : ℕ} {α : Fin p → ℝ}
    (hα : StrictAnti α) (hα₀ : ∀ i, 0 < α i) (i : Fin p) (k : Fin (p+q))
    (hk : k ≠ i.castAdd q) :
    (padSpectrum α : Fin (p+q) → ℝ) (i.castAdd q) ≠ padSpectrum α k := by
  revert hk
  refine Fin.addCases (fun j hj ↦ ?_) (fun j _ ↦ ?_) k
  · rw [padSpectrum_castAdd, padSpectrum_castAdd]
    exact fun h ↦ hj (congrArg (Fin.castAdd q) (hα.injective h).symm)
  · rw [padSpectrum_castAdd, padSpectrum_natAdd]
    exact (hα₀ i).ne'

private def swapBlocks {p q : ℕ} : Fin (p+q) ≃ Fin (p+q) :=
  (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p+q)).symm.trans
    ((Equiv.sumComm (Fin p) (Fin q)).trans
      ((finSumFinEquiv : Fin q ⊕ Fin p ≃ Fin (q+p)).trans (finCongr (Nat.add_comm q p))))

private def rightSpectrum {p q : ℕ} (β : Fin q → ℝ) (i : Fin (p+q)) : ℝ :=
  padSpectrum β (swapBlocks i)

private theorem rightSpectrum_left {p q : ℕ} (β : Fin q → ℝ) (i : Fin p) :
    rightSpectrum β (i.castAdd q) = 0 := by
  change rightSpectrum β ((finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p+q)) (.inl i)) = _
  simp only [rightSpectrum, swapBlocks, Equiv.trans_apply, Equiv.symm_apply_apply]
  change padSpectrum β ((i.natAdd q).cast (Nat.add_comm q p)) = 0
  simp [padSpectrum]

private theorem rightSpectrum_right {p q : ℕ} (β : Fin q → ℝ) (i : Fin q) :
    rightSpectrum β (i.natAdd p) = β i := by
  change rightSpectrum β ((finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p+q)) (.inr i)) = _
  simp only [rightSpectrum, swapBlocks, Equiv.trans_apply, Equiv.symm_apply_apply]
  change padSpectrum β ((i.castAdd p).cast (Nat.add_comm q p)) = β i
  simp [padSpectrum, i.isLt]

private theorem rightSpectrum_isolated {p q : ℕ} {β : Fin q → ℝ}
    (hβ : StrictAnti β) (hβ₀ : ∀ i, 0 < β i) (j : Fin q) (k : Fin (p+q))
    (hk : k ≠ j.natAdd p) :
    rightSpectrum β k ≠ rightSpectrum β (j.natAdd p) := by
  revert hk
  refine Fin.addCases (fun i _ ↦ ?_) (fun i hi ↦ ?_) k
  · rw [rightSpectrum_left, rightSpectrum_right]
    exact (hβ₀ j).ne
  · rw [rightSpectrum_right, rightSpectrum_right]
    exact fun h ↦ hi (congrArg (Fin.natAdd p) (hβ.injective h))

/-- Simple positive spectra of two nonempty blocks admit a PSD realization
with no nonzero common traceless Hermitian commutant, even though the padded
spectra may have repeated zero eigenvalues. -/
theorem exists_twoBlock_pair_traceless_commutant_eq_zero {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : StrictAnti α) (hβ : StrictAnti β) (hα₀ : ∀ i, 0 < α i) (hβ₀ : ∀ i, 0 < β i) :
    ∃ (A B : Square (p+q)) (hA : A.PosSemidef) (hB : B.PosSemidef),
      sortedSpectrum hA.isHermitian = padSpectrum α ∧
      sortedSpectrum hB.isHermitian = padSpectrum β ∧
      ∀ T : tracelessHermitian (p+q), Commute T.val A → Commute T.val B → T = 0 := by
  let n := p+q
  have hn : 0 < n := by dsimp only [n]; omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let ρ : ℂ := (Complex.I - 1) * Complex.ofReal ((n : ℝ)⁻¹)
  have hρIm : ρ.im = (n : ℝ)⁻¹ := by
    simp [ρ, Complex.mul_im, Complex.sub_im]
  have hρ : ρ ≠ 0 := by
    intro h
    rw [h, Complex.zero_im] at hρIm
    exact (inv_pos.mpr hnR).ne' hρIm.symm
  have hInv : 1 + (q : ℂ) * ρ ≠ 0 := by
    have hIm : (1 + (q : ℂ) * ρ).im = (q : ℝ) * (n : ℝ)⁻¹ := by
      simp [Complex.add_im, Complex.mul_im, hρIm]
    intro he
    rw [he, Complex.zero_im] at hIm
    exact (mul_pos (by exact_mod_cast hq) (inv_pos.mpr hnR)).ne' hIm.symm
  obtain ⟨U, hU⟩ := exists_unitary_add_constant hn
  let A := Matrix.diagonal fun i : Fin n ↦ (padSpectrum α i : ℂ)
  let D := Matrix.diagonal fun i : Fin n ↦ (rightSpectrum β i : ℂ)
  let H := Unitary.conjStarAlgAut ℂ _ U
  let B := H D
  let hA := isHermitian_diagonal_ofReal (padSpectrum (n := n) α)
  let hD := isHermitian_diagonal_ofReal (rightSpectrum (p := p) β)
  let hB := isHermitian_unitary_conjugate hD U
  have hAS : sortedSpectrum hA = padSpectrum α :=
    sortedSpectrum_diagonal _ (padSpectrum_antitone α hα.antitone (fun i ↦ (hα₀ i).le))
  have hDP : D.charpoly = (Matrix.diagonal fun i : Fin n ↦ (padSpectrum β i : ℂ)).charpoly := by
    change (Matrix.diagonal fun i : Fin n ↦ (rightSpectrum β i : ℂ)).charpoly = _
    rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal]
    exact (swapBlocks (p := p) (q := q)).prod_comp
      (fun i : Fin n ↦ Polynomial.X - Polynomial.C (padSpectrum β i : ℂ))
  have hDS : sortedSpectrum hD = padSpectrum β :=
    (sortedSpectrum_eq_of_charpoly_eq hD (isHermitian_diagonal_ofReal (padSpectrum β)) hDP).trans
      (sortedSpectrum_diagonal _ (padSpectrum_antitone β hβ.antitone (fun i ↦ (hβ₀ i).le)))
  have hBS : sortedSpectrum hB = padSpectrum β :=
    (sortedSpectrum_unitary_conjugate hD U).trans hDS
  have hAp : A.PosSemidef := (posSemidef_iff_sortedSpectrum_nonneg hA).mpr
    (hAS.symm ▸ padSpectrum_nonneg α (fun i ↦ (hα₀ i).le))
  have hBp : B.PosSemidef := (posSemidef_iff_sortedSpectrum_nonneg hB).mpr
    (hBS.symm ▸ padSpectrum_nonneg β (fun i ↦ (hβ₀ i).le))
  refine ⟨A, B, hAp, hBp, hAS, hBS, ?_⟩
  intro T hTA hTB
  let S := H.symm T.val
  have hS := hTB.map H.symm
  change Commute S (H.symm (H D)) at hS
  rw [StarAlgEquiv.symm_apply_apply] at hS
  have hTU : T.val * U.val = U.val * S := by
    have he : H S = T.val := H.apply_symm_apply T.val
    change Unitary.conjStarAlgAut ℂ _ U S = _ at he
    rw [Unitary.conjStarAlgAut_apply] at he
    calc
      _ = (U.val * S * U.valᴴ) * U.val := congrArg (fun C : Square n ↦ C * U.val) he.symm
      _ = _ := by
        have hUU : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
        rw [mul_assoc, hUU, mul_one]
  have hTiso (i : Fin p) (j : Fin n) (hj : j ≠ i.castAdd q) :
      T.val (i.castAdd q) j = 0 :=
    entry_eq_zero_of_isolated_diagonal hTA (padSpectrum_isolated hα hα₀ i j hj)
  have hTH := (mem_tracelessHermitian.mp T.property).1
  have hTiso' (i : Fin p) (j : Fin n) (hj : j ≠ i.castAdd q) :
      T.val j (i.castAdd q) = 0 := by
    rw [← hTH.apply j (i.castAdd q), hTiso i j hj, star_zero]
  have hSiso (j : Fin q) (i : Fin n) (hi : i ≠ j.natAdd p) :
      S i (j.natAdd p) = 0 :=
    entry_eq_zero_of_isolated_diagonal hS (rightSpectrum_isolated hβ hβ₀ j i hi)
  obtain ⟨z, hz⟩ := eq_smul_one_of_uniform_intertwiner hp hq hρ hInv
    hU hTiso hTiso' hSiso hTU
  have hTrace := (mem_tracelessHermitian.mp T.property).2
  have hTr : T.val.trace = 0 := by
    rw [← trace_eq_ofReal_re_of_isHermitian hTH, hTrace, Complex.ofReal_zero]
  rw [hz, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_fin] at hTr
  have hz₀ : z = 0 := (mul_eq_zero.mp hTr).resolve_right (Nat.cast_ne_zero.mpr hn.ne')
  apply Subtype.ext
  rw [hz, hz₀, zero_smul]
  rfl

/-- The irreducible PSD realization gives an open seed in the ordered
fixed-input two-block trace slice. -/
theorem exists_locally_realized_twoBlock_output_of_strictAnti {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : StrictAnti α) (hβ : StrictAnti β) (hα₀ : ∀ i, 0 < α i) (hβ₀ : ∀ i, 0 < β i) :
    ∃ γ, TwoBlockSpectra α β γ ∧
      ∀ᶠ s in 𝓝[{s | TraceCondition α β s}] γ, Antitone s → TwoBlockSpectra α β s := by
  obtain ⟨A, B, hA, hB, hAS, hBS, hComm⟩ :=
    exists_twoBlock_pair_traceless_commutant_eq_zero hp hq hα hβ hα₀ hβ₀
  exact ⟨sortedSpectrum (hA.add hB).isHermitian, ⟨A, B, hA, hB, hAS, hBS, rfl⟩,
    eventually_twoBlockSpectra_of_traceless_commutant hA hB hAS hBS hComm⟩

end QtSelection.LR.Horn
