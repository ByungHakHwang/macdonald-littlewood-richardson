import PartitionDivision.Macdonald.SelfAdjoint
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Applying a linear functional in one polynomial alphabet
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace QtSelection.Algebra

variable {K σ τ : Type*} [CommRing K]

private def tensorAlphabetEquiv :
    MvPolynomial σ K ⊗[K] MvPolynomial τ K ≃ₐ[K] MvPolynomial (σ ⊕ τ) K :=
  ((MvPolynomial.algebraTensorAlgEquiv (σ := τ) K (MvPolynomial σ K)).restrictScalars K).trans
    (((sumAlgEquiv K τ σ).symm).trans (renameEquiv K (Equiv.sumComm τ σ)))

private theorem tensorAlphabetEquiv_tmul (p : MvPolynomial σ K) (q : MvPolynomial τ K) :
    tensorAlphabetEquiv (p ⊗ₜ[K] q) = rename Sum.inl p * rename Sum.inr q := by
  unfold tensorAlphabetEquiv
  simp only [AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply, algebraTensorAlgEquiv_tmul,
    Algebra.smul_def, algebraMap_eq, map_mul, sumAlgEquiv_symm_C_eq_rename,
    sumAlgEquiv_symm_map_C, renameEquiv_apply, rename_rename]
  rfl

/-- Extend a linear functional on the right-hand alphabet to polynomials
in both alphabets, leaving the left variables as coefficients. -/
def applyRightAlphabet (f : MvPolynomial τ K →ₗ[K] K) :
    MvPolynomial (σ ⊕ τ) K →ₗ[K] MvPolynomial σ K :=
  (TensorProduct.rid K (MvPolynomial σ K)).toLinearMap.comp
    ((LinearMap.lTensor (MvPolynomial σ K) f).comp
      (tensorAlphabetEquiv (K := K) (σ := σ) (τ := τ)).symm.toLinearMap)

@[simp]
theorem applyRightAlphabet_rename_mul (f : MvPolynomial τ K →ₗ[K] K)
    (p : MvPolynomial σ K) (q : MvPolynomial τ K) :
    applyRightAlphabet f (rename Sum.inl p * rename Sum.inr q) = f q • p := by
  rw [← tensorAlphabetEquiv_tmul]
  simp [applyRightAlphabet]

end QtSelection.Algebra
