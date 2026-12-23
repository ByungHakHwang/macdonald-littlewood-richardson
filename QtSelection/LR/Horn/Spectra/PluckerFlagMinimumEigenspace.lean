import QtSelection.LR.Horn.Spectra.PluckerFlagHeadCoordinate

/-!
# The one-dimensional minimum diagonal eigenspace

The diagonal matrix with entries `2^i` acts on the full tensor with
eigenvalues `2^cost`. The least eigenspace is the line of the tensor at
the identity frame.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {r N : ι → ℕ}

/-- The diagonal separating the initial row choice from all others. -/
def flagRowSeparationDiagonal (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i ↦ (2 : ℂ)^i.val)

theorem pluckerTensorRepresentation_separation_apply (z : EuclideanSpace ℂ (PluckerTensorIndex (Fin n) r N))
    (x : PluckerTensorIndex (Fin n) r N) :
    (pluckerTensorRepresentation r N (flagRowSeparationDiagonal n) z) x = (2:ℂ)^(flagTensorRowCost x) * z x := by
  change (pluckerTensorMatrix r N (flagRowSeparationDiagonal n) *ᵥ (WithLp.ofLp z)) x = _
  rw [flagRowSeparationDiagonal, pluckerTensorMatrix_diagonal, Matrix.mulVec_diagonal]
  congr 1
  simp only [flagTensorDiagonalWeight, flagTensorRowCost, Finset.prod_pow_eq_pow_sum]

theorem complex_two_pow_injective : Function.Injective (fun a : ℕ ↦ (2:ℂ)^a) := by
  intro a b h
  have hn : (2:ℝ)^a = (2:ℝ)^b := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_pow, Complex.ofReal_ofNat] using h
  exact (pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective hn

omit [DecidableEq ι] in
theorem cyclicPluckerFlagVector_identity_ne_zero (h : ∀ s, r s ≤ n) (N : ι → ℕ) :
    cyclicPluckerFlagVector h N (1 : Matrix (Fin n) (Fin n) ℂ) ≠ 0 := by
  intro hZero
  have hHead := congrArg (fun z : EuclideanSpace ℂ (PluckerTensorIndex (Fin n) r N) ↦ z (pluckerHeadCoordinate h N)) hZero
  change flagPrefixTensor h N (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℂ)) (pluckerHeadCoordinate h N) = 0 at hHead
  rw [flagPrefixTensor_identity, ite_eq_left rfl] at hHead
  exact one_ne_zero hHead

/-- The standard cyclic vector has the minimum eigenvalue of the
positive separating diagonal. -/
theorem cyclicPluckerFlagVector_identity_separation_eigen (h : ∀ s, r s ≤ n) (N : ι → ℕ) :
    pluckerTensorRepresentation r N (flagRowSeparationDiagonal n) (cyclicPluckerFlagVector h N 1) =
      (2:ℂ)^(flagTensorRowCost (pluckerHeadCoordinate h N)) • cyclicPluckerFlagVector h N 1 := by
  ext x
  rw [pluckerTensorRepresentation_separation_apply]
  change ((2:ℂ)^(flagTensorRowCost x)) * flagPrefixTensor h N (fun _ ↦ 1) x =
    ((2:ℂ)^(flagTensorRowCost (pluckerHeadCoordinate h N))) * flagPrefixTensor h N (fun _ ↦ 1) x
  rw [flagPrefixTensor_identity]
  by_cases hx : x = pluckerHeadCoordinate h N
  · rw [hx]
  · simp only [ite_eq_right hx, mul_zero]

/-- Every vector in the minimum eigenspace is a multiple of the
standard cyclic vector. -/
theorem exists_smul_cyclicPluckerFlagVector_identity_of_minimum_eigen (h : ∀ s, r s ≤ n) (N : ι → ℕ)
    (z : EuclideanSpace ℂ (PluckerTensorIndex (Fin n) r N))
    (hz : pluckerTensorRepresentation r N (flagRowSeparationDiagonal n) z =
      (2:ℂ)^(flagTensorRowCost (pluckerHeadCoordinate h N)) • z) :
    ∃ c : ℂ, z = c • cyclicPluckerFlagVector h N 1 := by
  let y := pluckerHeadCoordinate h N
  refine ⟨z y,?_⟩
  ext x
  change z x = z y * flagPrefixTensor h N (fun _ ↦ 1) x
  rw [flagPrefixTensor_identity]
  by_cases hx : x = y
  · rw [hx, show y = pluckerHeadCoordinate h N from rfl, ite_eq_left rfl, mul_one]
  · rw [ite_eq_right hx, mul_zero]
    have hAt := congrArg (fun w : EuclideanSpace ℂ (PluckerTensorIndex (Fin n) r N) ↦ w x) hz
    have hAt' : (2:ℂ)^(flagTensorRowCost x) * z x = (2:ℂ)^(flagTensorRowCost y) * z x :=
      (pluckerTensorRepresentation_separation_apply z x).symm.trans hAt
    by_contra hNe
    have hPow := mul_right_cancel₀ hNe hAt'
    exact (flagTensorRowCost_head_lt h N hx).ne ((complex_two_pow_injective hPow).symm)

end QtSelection.LR.Horn
