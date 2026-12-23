import QtSelection.Geometry.Punctual.JordanBasis
import QtSelection.Geometry.Punctual.JordanCentralizer

/-!
# Matrix presentations of nilpotent endomorphisms
-/

noncomputable section

open Module

namespace QtSelection.Geometry.Punctual

variable {K : Type*} [Field K]

/-- The matrix of a Jordan chain basis is the block shift matrix. -/
theorem toMatrix_eq_jordanShift_of_chains {V : Type*} [AddCommGroup V] [Module K V]
    {d : ℕ} {size : Fin d → ℕ} (T : Module.End K V) (b : Basis (JordanCell size) K V)
    (hShift : ∀ (i : Fin d) (j : Fin (size i)), T (b ⟨i, j⟩) =
      if h : (j : ℕ) + 1 < size i then b ⟨i, ⟨(j : ℕ) + 1, h⟩⟩ else 0) :
    LinearMap.toMatrix b b T = jordanShift (K := K) size := by
  ext a c
  rw [LinearMap.toMatrix_apply, hShift c.1 c.2]
  by_cases h : (c.2 : ℕ) + 1 < size c.1
  · rw [dite_eq_left h, Basis.repr_self_apply]
    have hEq : (⟨c.1, ⟨(c.2 : ℕ) + 1, h⟩⟩ : JordanCell size) = a ↔
        a.1 = c.1 ∧ (a.2 : ℕ) = (c.2 : ℕ) + 1 := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · rcases a with ⟨i, j⟩
        rintro ⟨hi, hj⟩
        dsimp at hi hj
        subst i
        exact congrArg (Sigma.mk c.1) (Fin.ext hj.symm)
    simp only [jordanShift, hEq]
  · rw [dite_eq_right h, map_zero, Finsupp.zero_apply]
    symm
    apply ite_eq_right
    rintro ⟨h₁, h₂⟩
    exact h (calc
      (c.2 : ℕ) + 1 = (a.2 : ℕ) := h₂.symm
      _ < size a.1 := a.2.isLt
      _ = size c.1 := congrArg size h₁)

/-- Every nilpotent square matrix is a Jordan shift after an invertible change
of basis. The two rectangular transition matrices express the change directly
between the original basis and the dependent Jordan index type. -/
theorem exists_jordan_matrix_presentation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (hA : IsNilpotent A) :
    ∃ (d : ℕ) (size : Fin d → ℕ) (P : Matrix ι (JordanCell size) K)
      (Q : Matrix (JordanCell size) ι K),
      (∀ i, 0 < size i) ∧ (∑ i, size i) = Fintype.card ι ∧
      P * Q = 1 ∧ Q * P = 1 ∧ A = P * jordanShift (K := K) size * Q := by
  let v := Pi.basisFun K ι
  let T := Matrix.toLin v v A
  have hT : IsNilpotent T := by
    obtain ⟨k, hk⟩ := hA
    refine ⟨k, ?_⟩
    change (A.toLin v v) ^ k = 0
    rw [← Matrix.toLin_pow, hk, map_zero]
  obtain ⟨d, size, b, hPos, hShift⟩ := exists_jordan_basis_of_nilpotent K T hT
  let P := LinearMap.toMatrix b v (LinearMap.id : Module.End K (ι → K))
  let Q := LinearMap.toMatrix v b (LinearMap.id : Module.End K (ι → K))
  have hSize : (∑ i, size i) = Fintype.card ι :=
    (jordan_block_lengths_sum K b).trans (Module.finrank_eq_card_basis v)
  have hPQ : P * Q = 1 := by
    unfold P Q
    rw [← LinearMap.toMatrix_comp v b v, LinearMap.id_comp, LinearMap.toMatrix_id]
  have hQP : Q * P = 1 := by
    unfold P Q
    rw [← LinearMap.toMatrix_comp b v b, LinearMap.id_comp, LinearMap.toMatrix_id]
  refine ⟨d, size, P, Q, hPos, hSize, hPQ, hQP, ?_⟩
  rw [← toMatrix_eq_jordanShift_of_chains T b hShift]
  unfold P Q
  rw [← LinearMap.toMatrix_comp b b v, ← LinearMap.toMatrix_comp v b v,
    LinearMap.id_comp, LinearMap.comp_id, LinearMap.toMatrix_toLin]

end QtSelection.Geometry.Punctual
