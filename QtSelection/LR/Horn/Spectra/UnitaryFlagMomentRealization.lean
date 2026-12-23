import QtSelection.LR.Horn.Spectra.UnitaryFlagTensorClosure
import QtSelection.LR.Horn.Spectra.OrbitNeighborhood

/-!
# Hermitian realizations from balanced complete flags

The weighted prefix projections of each unitary flag telescope to a
unitarily conjugated diagonal spectrum minus its smallest eigenvalue.
Prescribed zero total trace removes the scalar part of the moment.
-/

noncomputable section

open Matrix
open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev UGroup (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ

/-- The consecutive gaps of an ordered spectral list. -/
def spectralListGap {n : ℕ} (v : Fin (n + 1) → ℝ) (r : Fin n) : ℝ :=
  v r.castSucc - v r.succ

/-- Prefix projectors of any unitary frame recover its prescribed
spectrum after subtracting the smallest spectral entry. -/
theorem sum_spectralListGap_prefixProjection {n : ℕ} (U : UGroup (n + 1))
    (v : Fin (n + 1) → ℝ) :
    (∑ r : Fin n, (spectralListGap v r : ℂ) •
      (flagPrefixFrame (Nat.succ_le_succ r.isLt.le) (U : Square (n + 1)) *
        (flagPrefixFrame (Nat.succ_le_succ r.isLt.le) (U : Square (n + 1)))ᴴ)) =
      Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal fun i ↦ (v i : ℂ)) -
        (v (Fin.last n) : ℂ) • 1 := by
  classical
  let D : Square (n + 1) := U
  let B (r : Fin n) : Square (n + 1) :=
    Matrix.diagonal fun i ↦ if i.val ≤ r.val then (1 : ℂ) else 0
  let P (r : Fin n) := flagPrefixFrame (Nat.succ_le_succ r.isLt.le) D
  have hP (r : Fin n) : P r * (P r)ᴴ = D * B r * Dᴴ := by
    let e : Fin (r.val + 1) ↪ Fin (n + 1) := ⟨Fin.castLE (Nat.succ_le_succ r.isLt.le),
      Fin.castLE_injective _⟩
    have hRange (i : Fin (n + 1)) : i ∈ Set.range e ↔ i.val ≤ r.val := by
      constructor
      · rintro ⟨j, rfl⟩
        exact Nat.le_of_lt_succ j.isLt
      · intro hi
        exact ⟨⟨i.val, Nat.lt_succ_of_le hi⟩, Fin.ext rfl⟩
    change D.submatrix id e * (D.submatrix id e)ᴴ = _
    rw [submatrix_columns_mul_conjTranspose]
    simp only [B, hRange]
  have hDiag :
      (∑ r : Fin n, (spectralListGap v r : ℂ) • B r) =
        Matrix.diagonal (fun i ↦ (v i : ℂ) - (v (Fin.last n) : ℂ)) := by
    ext i j
    rw [Matrix.sum_apply]
    by_cases h : i = j
    · subst j
      simp only [B, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      have hGap := sum_gap_of_mem_prefix v i
      rw [← Complex.ofReal_inj] at hGap
      push_cast at hGap
      convert hGap using 1
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : i.val ≤ r.val <;> simp [hr, spectralListGap]
    · simp [B, Matrix.diagonal_apply_ne _ h]
  have hLast : D * Matrix.diagonal (fun _ : Fin (n + 1) ↦ (v (Fin.last n) : ℂ)) * Dᴴ =
      (v (Fin.last n) : ℂ) • 1 := by
    have hConst : Matrix.diagonal (fun _ : Fin (n + 1) ↦ (v (Fin.last n) : ℂ)) =
        (v (Fin.last n) : ℂ) • (1 : Square (n + 1)) := by
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [hConst, Matrix.mul_smul, mul_one, Matrix.smul_mul,
      show D * Dᴴ = 1 from Unitary.coe_mul_star_self U]
  change (∑ r : Fin n, (spectralListGap v r : ℂ) • (P r * (P r)ᴴ)) = _
  simp_rw [hP, ← Matrix.smul_mul _ (D * _) Dᴴ, ← Matrix.mul_smul D]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hDiag, ← Matrix.diagonal_sub, Matrix.mul_sub,
    Matrix.sub_mul, hLast, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]

/-- Balanced complete flags with prescribed spectral gaps and zero total
trace yield a zero-sum family with the prescribed Hermitian spectra. -/
theorem exists_hermitian_zeroSum_of_balanced_unitaryFlags {n : ℕ}
    {ι : Type*} [Fintype ι] (U : ι → UGroup (n + 1)) (v : ι → Fin (n + 1) → ℝ)
    (hv : ∀ s, Antitone (v s)) (hTrace : (∑ s, ∑ i, v s i) = 0)
    (c : ℝ)
    (hMoment : (∑ p : ι × Fin n, (spectralListGap (v p.1) p.2 : ℂ) •
      (unitaryFlagPrefix U p * (unitaryFlagPrefix U p)ᴴ)) = (c : ℂ) • 1) :
    ∃ M : ι → Square (n + 1), ∃ hM : ∀ s, (M s).IsHermitian,
      (∑ s, M s) = 0 ∧ ∀ s, sortedSpectrum (hM s) = v s := by
  let M (s : ι) := Unitary.conjStarAlgAut ℂ _ (U s) (Matrix.diagonal fun i ↦ (v s i : ℂ))
  have hM (s : ι) : (M s).IsHermitian :=
    isHermitian_unitary_conjugate (isHermitian_diagonal_ofReal (v s)) (U s)
  have hSpec (s : ι) : sortedSpectrum (hM s) = v s :=
    (sortedSpectrum_unitary_conjugate (isHermitian_diagonal_ofReal (v s)) (U s)).trans
      (sortedSpectrum_diagonal _ (hv s))
  have hGapSum : (∑ p : ι × Fin n, (spectralListGap (v p.1) p.2 : ℂ) •
      (unitaryFlagPrefix U p * (unitaryFlagPrefix U p)ᴴ)) =
      ∑ s, (M s - (v s (Fin.last n) : ℂ) • 1) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun s _ ↦ sum_spectralListGap_prefixProjection (U s) (v s)
  rw [hGapSum, Finset.sum_sub_distrib] at hMoment
  let a := (c : ℂ) + ∑ s, (v s (Fin.last n) : ℂ)
  have hSum : (∑ s, M s) = a • 1 := by
    calc
      _ = (c : ℂ) • 1 + ∑ s, (v s (Fin.last n) : ℂ) • (1 : Square (n + 1)) :=
        sub_eq_iff_eq_add.mp hMoment
      _ = _ := by rw [← Finset.sum_smul, ← add_smul]
  have hTraceSum : (∑ s, M s).trace = (↑(∑ s, ∑ i, v s i) : ℂ) := by
    rw [Matrix.trace_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← hSpec s, ← trace_re_eq_sum_sortedSpectrum (hM s), trace_eq_ofReal_re_of_isHermitian (hM s)]
  rw [hTrace, Complex.ofReal_zero, hSum, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul] at hTraceSum
  have ha : a = 0 := (mul_eq_zero.mp hTraceSum).resolve_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  exact ⟨M, hM, hSum.trans (by rw [ha, zero_smul]), hSpec⟩

/-- A nonvanishing homogeneous invariant of complete flags realizes the
ordered spectral lists with those integer gaps and zero total trace. -/
theorem exists_hermitian_zeroSum_of_unitaryFlagTensorInvariant {n : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ι → UGroup (n + 1)) (v : ι → Fin (n + 1) → ℝ)
    (hv : ∀ s, Antitone (v s)) (hTrace : (∑ s, ∑ i, v s i) = 0)
    (N : ι × Fin n → ℕ) (hGap : ∀ p, (N p : ℝ) = spectralListGap (v p.1) p.2)
    {d : ℕ} (hd : 0 < d)
    (q : MvPolynomial (PluckerTensorIndex (Fin (n + 1)) (fun p : ι × Fin n ↦ p.2.val + 1) N) ℂ)
    (hq : q.IsHomogeneous d) (hNonzero : MvPolynomial.eval (unitaryFlagTensor D N) q ≠ 0)
    (hInv : ∀ (G : Square (n + 1)), G.det = 1 → ∀ x,
      MvPolynomial.eval (pluckerTensorMatrix (fun p : ι × Fin n ↦ p.2.val + 1) N G *ᵥ x) q =
        MvPolynomial.eval x q) :
    ∃ M : ι → Square (n + 1), ∃ hM : ∀ s, (M s).IsHermitian,
      (∑ s, M s) = 0 ∧ ∀ s, sortedSpectrum (hM s) = v s := by
  obtain ⟨U, c, hc⟩ := exists_balanced_unitaryFlags_of_tensorInvariant D N hd q hq hNonzero hInv
  simp_rw [hGap] at hc
  exact exists_hermitian_zeroSum_of_balanced_unitaryFlags U v hv hTrace c hc

end QtSelection.LR.Horn
