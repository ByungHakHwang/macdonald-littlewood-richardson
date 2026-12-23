import QtSelection.LR.Horn.Spectra.FlagPrefixMinors
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Prefix columns in unitary-upper triangular decomposition

The Gram–Schmidt factorization of a square matrix restricts to every
initial column segment. One unitary matrix accordingly normalizes all
prefixes of the same column flag.
-/

noncomputable section

open Matrix InnerProductSpace
open scoped Matrix

namespace QtSelection.LR.Horn

/-- Any square matrix factors into a unitary matrix and an upper triangular matrix. -/
theorem exists_unitary_mul_upperTriangular {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ, ∃ R : Matrix (Fin n) (Fin n) ℂ,
      R.IsUpperTriangular ∧ A = (U : Matrix (Fin n) (Fin n) ℂ) * R := by
  let e := EuclideanSpace.basisFun (Fin n) ℂ
  let f (j : Fin n) : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i ↦ A i j)
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) := by
    rw [finrank_euclideanSpace]
  let q := gramSchmidtOrthonormalBasis hn f
  let U : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨e.toBasis.toMatrix q, e.toMatrix_orthonormalBasis_mem_unitary q⟩
  let R := q.toBasis.toMatrix f
  refine ⟨U, R, gramSchmidtOrthonormalBasis_inv_isUpperTriangular hn f, ?_⟩
  change A = e.toBasis.toMatrix q.toBasis * q.toBasis.toMatrix f
  rw [Module.Basis.toMatrix_mul_toMatrix]
  ext i j
  rfl

/-- The first columns of a unitary matrix form an orthonormal frame. -/
theorem flagPrefixFrame_conjTranspose_mul {n k : ℕ} (hk : k ≤ n)
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (flagPrefixFrame hk (U : Matrix (Fin n) (Fin n) ℂ))ᴴ *
      flagPrefixFrame hk (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  let A : Matrix (Fin n) (Fin n) ℂ := U
  let e := Fin.castLE hk
  have hU : Aᴴ * A = 1 := Unitary.coe_star_mul_self U
  unfold flagPrefixFrame
  rw [Matrix.conjTranspose_submatrix]
  change Aᴴ.submatrix e (Equiv.refl (Fin n)) * A.submatrix (Equiv.refl (Fin n)) e = _
  rw [Matrix.submatrix_mul_equiv, hU, Matrix.submatrix_one e (Fin.castLE_injective hk)]

end QtSelection.LR.Horn
