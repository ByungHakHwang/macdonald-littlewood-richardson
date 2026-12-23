import QtSelection.LR.Horn.Spectra.SpectralFlagNormMinimum
import QtSelection.LR.Horn.Spectra

/-!
# The projection moment of a Hermitian eigenflag

The weighted sum of the projections onto the first (r+1) eigenvectors,
with consecutive decreasing spectral differences as weights, recovers the
matrix shifted by its smallest eigenvalue.
-/

noncomputable section

open Matrix
open scoped Matrix

namespace QtSelection.LR.Horn

private theorem submatrix_columns_conjTranspose_mul {m k : Type*}
    [Fintype m] [DecidableEq m] [DecidableEq k]
    (D : Matrix m m ℂ) (hD : Dᴴ * D = 1) (f : k ↪ m) :
    (D.submatrix id f)ᴴ * D.submatrix id f = 1 := by
  rw [Matrix.conjTranspose_submatrix]
  change Dᴴ.submatrix f (Equiv.refl m) * D.submatrix (Equiv.refl m) f = _
  rw [Matrix.submatrix_mul_equiv, hD, Matrix.submatrix_one f f.injective]

/-- The column projection of a submatrix is the conjugate of its column mask. -/
theorem submatrix_columns_mul_conjTranspose {m k : Type*}
    [Fintype m] [DecidableEq m] [Fintype k]
    (D : Matrix m m ℂ) (f : k ↪ m) :
    D.submatrix id f * (D.submatrix id f)ᴴ =
      D * Matrix.diagonal (fun i ↦ if i ∈ Set.range f then (1 : ℂ) else 0) * Dᴴ := by
  classical
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.submatrix_apply, id_eq]
  let g (a : m) : ℂ := (D i a * (if a ∈ Set.range f then (1 : ℂ) else 0)) * Dᴴ a j
  calc
    (∑ a, D i (f a) * (D.submatrix id f)ᴴ a j) = ∑ a, g (f a) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [g, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
        Set.mem_range_self, ite_true, mul_one]
    _ = ∑ a ∈ Finset.univ.map f, g a := (Finset.sum_map _ _ _).symm
    _ = _ := by
      have hRange : Finset.univ.map f = (Finset.univ : Finset m).filter (· ∈ Set.range f) := by
        ext x
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, Set.mem_range]
      rw [hRange, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a ∈ Set.range f
      · simp only [g, ite_eq_left ha, mul_one]
      · simp only [g, ite_eq_right ha, mul_zero, zero_mul]

/-- The spectral gaps over prefixes containing an index telescope to the
value at that index minus the last value. -/
theorem sum_gap_of_mem_prefix {n : ℕ} (vals : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (∑ r : Fin n, if i.val ≤ r.val then vals r.castSucc - vals r.succ else 0) =
      vals i - vals (Fin.last n) := by
  let u (j : ℕ) : ℝ := if hj : j < n + 1 then vals ⟨j, hj⟩ else 0
  let v (r : ℕ) : ℝ := if i.val ≤ r then u r - u (r + 1) else 0
  have hu (j : Fin (n + 1)) : u j.val = vals j := dite_eq_left j.isLt
  have hFun (r : Fin n) :
      (if i.val ≤ r.val then vals r.castSucc - vals r.succ else 0) = v r.val := by
    rw [← hu r.castSucc, ← hu r.succ]
    rfl
  have hRange :
      (Finset.range n).filter (i.val ≤ ·) = Finset.Ico i.val n := by
    ext j
    simp [and_comm]
  simp_rw [hFun]
  rw [Fin.sum_univ_eq_sum_range v]
  unfold v
  rw [← Finset.sum_filter, hRange,
    Finset.sum_Ico_eq_sub _ (Nat.le_of_lt_succ i.isLt), Finset.sum_range_sub', Finset.sum_range_sub',
    ← hu i, ← hu (Fin.last n)]
  change u 0 - u n - (u 0 - u i.val) = u i.val - u n
  ring

variable {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}

/-- The inclusion of a sorted prefix into Mathlib's eigenvector indices. -/
private def spectralPrefixEmbedding (r : Fin n) : Fin (r.val + 1) ↪ Fin (n + 1) :=
  ⟨fun j ↦ spectrumIndex (n + 1) (Fin.castLE (Nat.succ_le_succ r.isLt.le) j),
    (spectrumIndex (n + 1)).injective.comp (Fin.castLE_injective _)⟩

/-- The first (r+1) eigenvectors as a rectangular orthonormal frame. -/
def spectralPrefixFrame (hA : A.IsHermitian) (r : Fin n) :
    Matrix (Fin (n + 1)) (Fin (r.val + 1)) ℂ :=
  (hA.eigenvectorUnitary : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).submatrix id
    (spectralPrefixEmbedding r)

/-- Consecutive differences of the decreasing spectrum give nonnegative weights. -/
def spectralGapWeight (hA : A.IsHermitian) (r : Fin n) : ℝ :=
  sortedSpectrum hA r.castSucc - sortedSpectrum hA r.succ

theorem spectralGapWeight_nonneg (hA : A.IsHermitian) (r : Fin n) :
    0 ≤ spectralGapWeight hA r :=
  sub_nonneg.mpr <| sortedSpectrum_antitone hA (Nat.le_succ r.val)

theorem spectralPrefixFrame_conjTranspose_mul (hA : A.IsHermitian) (r : Fin n) :
    (spectralPrefixFrame hA r)ᴴ * spectralPrefixFrame hA r = 1 :=
  submatrix_columns_conjTranspose_mul _ (Unitary.coe_star_mul_self hA.eigenvectorUnitary) _

private theorem mem_range_spectralPrefixEmbedding (r : Fin n) (i : Fin (n + 1)) :
    i ∈ Set.range (spectralPrefixEmbedding r) ↔ ((spectrumIndex (n + 1)).symm i).val ≤ r.val := by
  constructor
  · rintro ⟨j, rfl⟩
    change ((spectrumIndex (n + 1)).symm
      (spectrumIndex (n + 1) (Fin.castLE (Nat.succ_le_succ r.isLt.le) j))).val ≤ r.val
    rw [Equiv.symm_apply_apply]
    exact Nat.le_of_lt_succ j.isLt
  · intro hi
    refine ⟨⟨((spectrumIndex (n + 1)).symm i).val, Nat.lt_succ_of_le hi⟩, ?_⟩
    exact (spectrumIndex (n + 1)).apply_symm_apply i

/-- The spectral gaps and prefix projection matrices give the shifted Hermitian matrix. -/
theorem sum_spectralGapWeight_spectralPrefixProjection (hA : A.IsHermitian) :
    (∑ r, (spectralGapWeight hA r : ℂ) •
      (spectralPrefixFrame hA r * (spectralPrefixFrame hA r)ᴴ)) =
      A - (sortedSpectrum hA (Fin.last n) : ℂ) • 1 := by
  let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := hA.eigenvectorUnitary
  let a := sortedSpectrum hA (Fin.last n)
  have hDAdj : D * Dᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hSpec : A = D * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * Dᴴ := by
    change A = D * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Dᴴ
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, D] using
      hA.spectral_theorem
  have ha : (a : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
      D * ((a : ℂ) • Matrix.diagonal (fun _ ↦ 1)) * Dᴴ := by
    rw [Matrix.diagonal_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hDAdj]
  have hProjection (r : Fin n) :
      spectralPrefixFrame hA r * (spectralPrefixFrame hA r)ᴴ =
        D * Matrix.diagonal (fun i ↦
          if ((spectrumIndex (n + 1)).symm i).val ≤ r.val then (1 : ℂ) else 0) * Dᴴ := by
    unfold spectralPrefixFrame
    rw [submatrix_columns_mul_conjTranspose]
    simp only [mem_range_spectralPrefixEmbedding, D]
  calc
    _ = D * Matrix.diagonal (fun i ↦ ∑ r, if ((spectrumIndex (n + 1)).symm i).val ≤ r.val
          then (spectralGapWeight hA r : ℂ) else 0) * Dᴴ := by
      simp_rw [hProjection, ← Matrix.smul_mul _ (D * _) Dᴴ, ← Matrix.mul_smul D,
        ← Matrix.diagonal_smul]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum]
      apply congrArg (· * Dᴴ)
      apply congrArg (D * ·)
      ext i j
      rw [Matrix.sum_apply]
      by_cases hij : i = j
      · subst j
        simp only [Matrix.diagonal_apply_eq]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases h : ((spectrumIndex (n + 1)).symm i).val ≤ r.val <;> simp [h]
      · simp [Matrix.diagonal_apply_ne _ hij]
    _ = _ := by
      rw [ha]
      have hDiff := congrArg (· - D * ((a : ℂ) • Matrix.diagonal (fun _ ↦ 1)) * Dᴴ) hSpec
      rw [hDiff, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
      apply congrArg (· * Dᴴ)
      apply congrArg (D * ·)
      apply congrArg Matrix.diagonal
      funext i
      have hGap := sum_gap_of_mem_prefix (sortedSpectrum hA) ((spectrumIndex (n + 1)).symm i)
      rw [← Complex.ofReal_inj] at hGap
      push_cast at hGap
      simp only [sortedSpectrum_eq_comp, Function.comp_apply, Equiv.apply_symm_apply] at hGap
      convert hGap using 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases h : ((spectrumIndex (n + 1)).symm i).val ≤ r.val <;>
          simp [h, spectralGapWeight, sortedSpectrum_eq_comp]
      · simp [a, sortedSpectrum_eq_comp]

/-- Eigenflags of a Hermitian family whose sum is zero minimize the
weighted log Gram determinant along every traceless Hermitian direction. -/
theorem spectralEigenflag_weightedFrameLogDet_minimum {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hM : ∀ s, (M s).IsHermitian)
    (hZero : ∑ s, M s = 0) (hA : A.IsHermitian) (hTrace : A.trace = 0) (t : ℝ) :
    weightedFrameLogDet (fun p : ι × Fin n ↦ spectralPrefixFrame (hM p.1) p.2)
        (fun p ↦ spectralGapWeight (hM p.1) p.2) A 0 ≤
      weightedFrameLogDet (fun p : ι × Fin n ↦ spectralPrefixFrame (hM p.1) p.2)
        (fun p ↦ spectralGapWeight (hM p.1) p.2) A t := by
  let c := -(∑ s, sortedSpectrum (hM s) (Fin.last n))
  refine weightedFrameLogDet_minimum
    (fun p : ι × Fin n ↦ spectralPrefixFrame (hM p.1) p.2)
    (fun p ↦ spectralPrefixFrame_conjTranspose_mul (hM p.1) p.2)
    (fun p ↦ spectralGapWeight (hM p.1) p.2)
    (fun p ↦ spectralGapWeight_nonneg (hM p.1) p.2) hA hTrace t c ?_
  rw [Fintype.sum_prod_type]
  have hMoment := Finset.sum_congr (s₁ := Finset.univ) rfl fun s _ ↦
    sum_spectralGapWeight_spectralPrefixProjection (hM s)
  rw [hMoment, Finset.sum_sub_distrib, hZero, zero_sub, ← Finset.sum_smul]
  simp [c]

end QtSelection.LR.Horn
