import QtSelection.Macdonald.KernelJet.InverseGram
import QtSelection.Macdonald.KernelJet.Pairing
import QtSelection.Macdonald.KernelJet.Product
import QtSelection.Macdonald.KernelJet.SchurMatrix

/-!
# Schur Gram coefficients at the diagonal jet

The generating-monomial kernel and the Schur Gram matrix are inverses. The
kernel specializes to the identity in Schur coordinates, so its first-order
coefficient is the negative of the first-order Gram matrix.
-/

noncomputable section

namespace QtSelection.Macdonald.KernelJet

open Finset MvPolynomial FirstOrder TrivSqZeroExt TauCeti

/-- The Schur Gram matrix of the regular Macdonald pairing at the diagonal jet. -/
def gramJet (N d : ℕ) : Matrix (SchurIndex N d) (SchurIndex N d) (DualNumber DiagonalField) :=
  schurGram (jetPairing N d)

private theorem splitDualCoefficients_map_inl {σ : Type*} (p : MvPolynomial σ DiagonalField) :
    splitDualCoefficients
      (MvPolynomial.map (inlHom DiagonalField DiagonalField) p) = inl p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, splitDualCoefficients_C, inlHom_apply, fst_inl, snd_inl, map_zero]
    rfl
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, inl_add]
  | mul_X p i hp =>
    rw [map_mul, map_X, map_mul, hp, splitDualCoefficients_X, inl_mul]

private theorem split_rename_schur {N d : ℕ} (f : Fin N → Fin N ⊕ Fin N) (i : d.Partition) :
    splitDualCoefficients (rename f (schurPoly (Fin N) (DualNumber DiagonalField) i)) =
      inl (rename f (schurPoly (Fin N) DiagonalField i)) := by
  rw [← map_schurPoly i (inlHom DiagonalField DiagonalField),
    ← map_rename, splitDualCoefficients_map_inl]

theorem split_polynomialOfMatrix_fst {N d : ℕ}
    (M : Matrix (SchurIndex N d) (SchurIndex N d) (DualNumber DiagonalField)) :
    (splitDualCoefficients (polynomialOfMatrix M)).fst = polynomialOfMatrix (matrixFirst M) := by
  simp only [polynomialOfMatrix, smul_eq_C_mul, map_sum, map_mul, split_rename_schur,
    splitDualCoefficients_C, matrixFirst, Matrix.map_apply, fst_sum, fst_mul, fst_inl, parts_fst]

theorem split_polynomialOfMatrix_snd {N d : ℕ}
    (M : Matrix (SchurIndex N d) (SchurIndex N d) (DualNumber DiagonalField)) :
    (splitDualCoefficients (polynomialOfMatrix M)).snd = polynomialOfMatrix (matrixSecond M) := by
  simp only [polynomialOfMatrix, smul_eq_C_mul, map_sum, map_mul, split_rename_schur,
    splitDualCoefficients_C, matrixSecond, Matrix.map_apply, snd_sum, DualNumber.snd_mul, fst_mul,
    fst_inl, snd_inl, parts_fst, parts_snd, mul_zero, zero_mul, zero_add]

/-- The base kernel is the polynomial of the identity Schur coefficient matrix. -/
theorem kernelPoly_zero_zero_eq_polynomialOfMatrix_one (N d : ℕ) :
    kernelPoly (N := N) (0 : DiagonalField) 0 d =
      polynomialOfMatrix (1 : Matrix (SchurIndex N d) (SchurIndex N d) DiagonalField) := by
  classical
  rw [← sumAlgEquiv_symm_macdonaldKernel, macdonaldKernel_zero_zero_eq_schur]
  simp only [map_sum, map_mul, sumAlgEquiv_symm_map_C, sumAlgEquiv_symm_C_eq_rename]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun μ : d.Partition ↦ μ.parts.card ≤ Fintype.card (Fin N))]
  have hz : ∑ μ : {μ : d.Partition // ¬μ.parts.card ≤ Fintype.card (Fin N)},
      rename Sum.inl (schurPoly (Fin N) DiagonalField μ.1) *
        rename Sum.inr (schurPoly (Fin N) DiagonalField μ.1) = 0 := by
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    have hh : schurPoly (Fin N) DiagonalField μ.1 = 0 :=
      (schurPoly_eq_zero_iff μ.1).mpr (by
        rw [YoungDiagram.colLen_zero_ofPartition]
        exact not_le.mp μ.2)
    rw [hh, map_zero, map_zero, zero_mul]
  rw [hz, add_zero]
  simp only [polynomialOfMatrix, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    sum_ite_eq, mem_univ, ite_true]

private theorem matrixFirst_kernelCoordinates_jet (N d : ℕ) :
    matrixFirst (kernelCoordinates qJet tJet N d) = 1 := by
  apply polynomialOfMatrix_injective
  rw [← split_polynomialOfMatrix_fst, polynomialOfMatrix_kernelCoordinates,
    kernelPoly_jet_fst, kernelPoly_zero_zero_eq_polynomialOfMatrix_one]

/-- The Schur basis is orthonormal after diagonal specialization. -/
theorem matrixFirst_gramJet (N d : ℕ) : matrixFirst (gramJet N d) = 1 := by
  exact (matrixFirst_eq_one_and_matrixSecond_eq_neg_of_mul_eq_one
    (gramJet N d) (kernelCoordinates qJet tJet N d)
    (schurGram_mul_kernelCoordinates (isUnit_det_macdonaldGFamily_jet N d))
    (matrixFirst_kernelCoordinates_jet N d)).1

/-- The first-order Schur Gram coefficients are the negatives of those of the kernel. -/
theorem matrixSecond_gramJet (N d : ℕ) :
    matrixSecond (gramJet N d) = -matrixSecond (kernelCoordinates qJet tJet N d) := by
  exact (matrixFirst_eq_one_and_matrixSecond_eq_neg_of_mul_eq_one
    (gramJet N d) (kernelCoordinates qJet tJet N d)
    (schurGram_mul_kernelCoordinates (isUnit_det_macdonaldGFamily_jet N d))
    (matrixFirst_kernelCoordinates_jet N d)).2

end QtSelection.Macdonald.KernelJet
