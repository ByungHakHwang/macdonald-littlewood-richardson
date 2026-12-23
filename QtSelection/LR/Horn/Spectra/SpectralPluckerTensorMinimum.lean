import QtSelection.LR.Horn.Spectra.RectangularCauchyBinet
import QtSelection.LR.Horn.Spectra.SpectralEigenflagSLMinimum

/-!
# Polynomial Plücker norm of balanced eigenflags

For integer spectral gaps the weighted log Gram determinant is the logarithm
of the squared Euclidean norm of the corresponding Plücker tensor.
-/

noncomputable section

open Matrix
open scoped Matrix ComplexOrder

namespace QtSelection.LR.Horn

/-- A choice of a Plücker index for each repeated frame. -/
abbrev PluckerTensorIndex (m : Type*) {ι : Type*} (r N : ι → ℕ) :=
  (p : Σ s, Fin (N s)) → Set.powersetCard m (r p.1)

variable {m ι : Type*} [Fintype ι] {r : ι → ℕ}

/-- A tensor coordinate is the product of the corresponding maximal minors of the frames. -/
def pluckerTensorCoordinate [LinearOrder m] (B : ∀ s, Matrix m (Fin (r s)) ℂ) (N : ι → ℕ)
    (x : PluckerTensorIndex m r N) : ℂ :=
  ∏ p : Σ s, Fin (N s), ((B p.1).submatrix (Set.powersetCard.ofFinEmbEquiv.symm (x p)) id).det

variable [DecidableEq ι]

/-- The squared norm of the Plücker tensor is the product of the repeated Gram determinants. -/
theorem sum_sq_pluckerTensorCoordinate [Fintype m] [LinearOrder m]
    (B : ∀ s, Matrix m (Fin (r s)) ℂ) (N : ι → ℕ) :
    (∑ x : PluckerTensorIndex m r N, ‖pluckerTensorCoordinate B N x‖ ^ 2) =
      ∏ s, ((B s)ᴴ * B s).det.re ^ N s := by
  classical
  simp only [pluckerTensorCoordinate, Complex.norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (p : Σ s, Fin (N s)) (S : Set.powersetCard m (r p.1)) ↦
    ‖((B p.1).submatrix (Set.powersetCard.ofFinEmbEquiv.symm S) id).det‖ ^ 2)]
  simp only [← re_det_gram_eq_sum_sq_plucker, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun s _ ↦ Fin.prod_const (N s) ((B s)ᴴ * B s).det.re

private theorem re_det_gram_pos_of_mulVec_injective [Fintype m] {d : ℕ}
    (B : Matrix m (Fin d) ℂ) (hB : Function.Injective B.mulVec) :
    0 < (Bᴴ * B).det.re := by
  have hp := Matrix.PosDef.conjTranspose_mul_self B hB
  have hDet : (Bᴴ * B).det.re = ∏ i, hp.isHermitian.eigenvalues i := by
    rw [hp.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod (K := ℂ)]
    rfl
  rw [hDet]
  exact Finset.prod_pos fun i _ ↦ hp.eigenvalues_pos i

/-- For balanced Hermitian eigenflags with integer spectral gaps, the
Plücker tensor has squared norm at least one under every determinant-one change. -/
theorem one_le_sum_sq_spectralPluckerTensor {n : ℕ}
    (M : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hM : ∀ s, (M s).IsHermitian)
    (hZero : ∑ s, M s = 0) (N : ι × Fin n → ℕ)
    (hN : ∀ p, (N p : ℝ) = spectralGapWeight (hM p.1) p.2)
    (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hG : G.det = 1) :
    1 ≤ ∑ x : PluckerTensorIndex (Fin (n + 1)) (fun p : ι × Fin n ↦ p.2.val + 1) N,
      ‖pluckerTensorCoordinate (fun p ↦ G * spectralPrefixFrame (hM p.1) p.2) N x‖ ^ 2 := by
  let U (p : ι × Fin n) := spectralPrefixFrame (hM p.1) p.2
  let B (p : ι × Fin n) := G * U p
  let d (p : ι × Fin n) := ((B p)ᴴ * B p).det.re
  have hU (p : ι × Fin n) : Function.Injective (U p).mulVec := by
    refine Function.LeftInverse.injective (g := (U p)ᴴ.mulVec) fun x ↦ ?_
    rw [Matrix.mulVec_mulVec, spectralPrefixFrame_conjTranspose_mul, Matrix.one_mulVec]
  have hUnit : IsUnit G := Matrix.isUnit_iff_isUnit_det G |>.mpr (hG ▸ isUnit_one)
  have hB (p : ι × Fin n) : Function.Injective (B p).mulVec := by
    intro x y hxy
    change (G * U p) *ᵥ x = (G * U p) *ᵥ y at hxy
    simp only [← Matrix.mulVec_mulVec] at hxy
    exact hU p (Matrix.mulVec_injective_of_isUnit hUnit hxy)
  have hp (p : ι × Fin n) : 0 < d p := re_det_gram_pos_of_mulVec_injective (B p) (hB p)
  change 1 ≤ ∑ x, ‖pluckerTensorCoordinate B N x‖ ^ 2
  rw [sum_sq_pluckerTensorCoordinate]
  change 1 ≤ ∏ p, (d p) ^ N p
  apply (Real.log_nonneg_iff (Finset.prod_pos fun p _ ↦ pow_pos (hp p) _)).mp
  rw [Real.log_prod (fun p _ ↦ (pow_pos (hp p) _).ne')]
  simp only [Real.log_pow, hN]
  exact spectralEigenflag_log_gram_det_nonneg M hM hZero G hG

end QtSelection.LR.Horn
