import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Prefix minors and upper triangular matrices

The maximal minors of the first columns of a frame transform by the
diagonal character of the corresponding leading block.
-/

open scoped Matrix

namespace QtSelection.LR.Horn

variable {R : Type*} [CommRing R] {n r : ℕ}

/-- The first `r` columns of a square frame. -/
def flagPrefixFrame (h : r ≤ n) (F : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin r) R :=
  F.submatrix id (Fin.castLE h)

/-- A fixed left action applies to each flag prefix. -/
theorem flagPrefixFrame_mul_left (h : r ≤ n) (G F : Matrix (Fin n) (Fin n) R) :
    flagPrefixFrame h (G * F) = G * flagPrefixFrame h F := by
  ext i j
  simp [flagPrefixFrame, Matrix.mul_apply]

/-- An upper triangular right action on a prefix only uses its
leading square block. -/
theorem flagPrefixFrame_mul_right (h : r ≤ n) (F U : Matrix (Fin n) (Fin n) R) (hU : U.IsUpperTriangular) :
    flagPrefixFrame h (F * U) = flagPrefixFrame h F * U.submatrix (Fin.castLE h) (Fin.castLE h) := by
  classical
  ext i j
  simp only [flagPrefixFrame, Matrix.submatrix_apply, Matrix.mul_apply, id_eq]
  let e := Fin.castLEEmb h
  change (∑ k : Fin n, F i k * U k (e j)) = ∑ k : Fin r, F i (e k) * U (e k) (e j)
  rw [← Finset.sum_map (f := fun k : Fin n ↦ F i k * U k (e j))]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  have hkr : r ≤ k.val := by
    by_contra! hlt
    exact hk (Finset.mem_map.mpr ⟨⟨k.val,hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  have hjk : e j < k := j.isLt.trans_le hkr
  rw [hU (show id (e j) < id k from hjk), mul_zero]

/-- Every maximal prefix minor scales by the product of the first
diagonal entries under upper triangular right multiplication. -/
theorem det_flagPrefixFrame_mul_right (h : r ≤ n) (F U : Matrix (Fin n) (Fin n) R)
    (hU : U.IsUpperTriangular) (s : Fin r → Fin n) :
    ((flagPrefixFrame h (F * U)).submatrix s id).det =
      ((flagPrefixFrame h F).submatrix s id).det * ∏ k : Fin r, U (Fin.castLE h k) (Fin.castLE h k) := by
  rw [flagPrefixFrame_mul_right h F U hU,
    Matrix.submatrix_mul _ _ s id id Function.bijective_id, Matrix.submatrix_id_id, Matrix.det_mul]
  have hUpper : (U.submatrix (Fin.castLE h) (Fin.castLE h)).IsUpperTriangular := by
    intro i j hij
    apply hU (show (Fin.castLE h j).val < (Fin.castLE h i).val from hij)
  rw [Matrix.det_of_isUpperTriangular hUpper]
  rfl

end QtSelection.LR.Horn
