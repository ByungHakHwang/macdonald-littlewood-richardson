import QtSelection.LR.Horn.Spectra.HomogeneousRepresentationCoefficients
import QtSelection.LR.Horn.Spectra.PluckerTensorHomogeneousMatrix

/-!
# Homogeneous coefficients of the actual cyclic flag module

Restricting the compound tensor action to its cyclic span preserves
the homogeneous polynomial coefficient degree.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {r : ι → ℕ}

/-- The cyclic flag representation has polynomial coefficients of the
total number of cells in its repeated prefix columns. -/
theorem hasHomogeneousMatrixCoefficients_cyclicPluckerFlagSpan (h : ∀ s, r s ≤ n) (N : ι → ℕ) :
    HasHomogeneousMatrixCoefficients (cyclicPluckerFlagSpan h N).toRepresentation (∑ s, N s * r s) := by
  classical
  let K := PluckerTensorIndex (Fin n) r N
  let E := EuclideanSpace ℂ K
  let U := cyclicPluckerFlagSpan h N
  let W := U.toSubmodule
  intro f v
  let a : E →ₗ[ℂ] ℂ := f.comp W.orthogonalProjectionOnto.toLinearMap
  let b := EuclideanSpace.basisFun K ℂ
  let P : MvPolynomial (Fin n × Fin n) ℂ := ∑ x : K, ∑ y : K,
    (a (b x) * v.val y) • pluckerTensorMatrixPolynomial r N x y
  refine ⟨P,?_,?_⟩
  · apply MvPolynomial.IsHomogeneous.sum
    intro x _
    apply MvPolynomial.IsHomogeneous.sum
    intro y _
    rw [MvPolynomial.smul_eq_C_mul]
    exact (isHomogeneous_pluckerTensorMatrixPolynomial r N x y).C_mul _
  · intro G
    let w := U.toRepresentation G v
    have hCoord (x : K) : w.val x = ∑ y : K, pluckerTensorMatrix r N G x y * v.val y := rfl
    have hRepr (x : K) : b.toBasis.repr w.val x = w.val x := rfl
    have hExpand : (∑ x : K, w.val x * a (b x)) = f w := by
      calc
        _ = a (∑ x : K, b.toBasis.repr w.val x • b.toBasis x) := by
          simp only [map_sum, map_smul, smul_eq_mul, hRepr]
          rfl
        _ = f w := by
          rw [b.toBasis.sum_repr]
          change f (W.orthogonalProjectionOnto w.val) = f w
          rw [W.orthogonalProjectionOnto_mem_subspace_eq_self]
    calc
      matrixPolynomialEval G P = ∑ x : K, ∑ y : K,
          (a (b x) * v.val y) * pluckerTensorMatrix r N G x y := by
        simp only [matrixPolynomialEval, P, map_sum, MvPolynomial.smul_eval,
          eval_pluckerTensorMatrixPolynomial]
      _ = ∑ x : K, w.val x * a (b x) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [hCoord, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = f w := hExpand

end QtSelection.LR.Horn
