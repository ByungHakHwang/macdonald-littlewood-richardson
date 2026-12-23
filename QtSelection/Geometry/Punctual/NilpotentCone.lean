module

public import QtSelection.Geometry.Punctual.FilteredFinite
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# A dimension bound for the matrix nilpotent cone

Projection to the off-diagonal coordinates is finite. In the coordinate
ring, the `n`-th power of a diagonal coordinate equals the characteristic
determinant evaluated at that coordinate. The identity permutation term is
zero, and any other term has at least one off-diagonal entry. Thus each such
determinant has diagonal total degree at most `n - 1`.
-/

@[expose] public noncomputable section

namespace QtSelection.Geometry.Punctual

open MvPolynomial

/-- The off-diagonal entries of a square matrix. -/
def OffDiagonal (ι : Type*) : Type _ := {p : ι × ι // p.1 ≠ p.2}

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

instance : Fintype (OffDiagonal ι) := inferInstanceAs (Fintype {p : ι × ι // p.1 ≠ p.2})

theorem card_offDiagonal :
    Fintype.card (OffDiagonal ι) = Fintype.card ι * Fintype.card ι - Fintype.card ι := by
  let e : {p : ι × ι // p.1 = p.2} ≃ ι :=
    ⟨fun p ↦ p.val.1, fun i ↦ ⟨(i, i), rfl⟩,
      fun ⟨⟨i, j⟩, h⟩ ↦ by cases h; rfl, fun _ ↦ rfl⟩
  change Fintype.card {p : ι × ι // ¬ p.1 = p.2} = _
  rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_congr e]

/-- A square matrix with independent diagonal variables and fixed
off-diagonal coefficients. -/
def matrixWithDiagonalVariables {ν R : Type*} [CommRing R] (label : ι → ν)
    (a : OffDiagonal ι → R) : Matrix ι ι (MvPolynomial ν R) :=
  Matrix.of fun i j ↦ if h : i = j then X (label i) else C (a ⟨(i, j), h⟩)

omit [Fintype ι] in
@[simp]
theorem matrixWithDiagonalVariables_diag {ν R : Type*} [CommRing R]
    (label : ι → ν) (a : OffDiagonal ι → R) (i : ι) :
    matrixWithDiagonalVariables label a i i = X (label i) := by
  simp [matrixWithDiagonalVariables]

omit [Fintype ι] in
theorem matrixWithDiagonalVariables_offDiag {ν R : Type*} [CommRing R]
    (label : ι → ν) (a : OffDiagonal ι → R) {i j : ι} (h : i ≠ j) :
    matrixWithDiagonalVariables label a i j = C (a ⟨(i, j), h⟩) := by
  simp [matrixWithDiagonalVariables, h]

/-- Over a reduced coefficient ring, a matrix is nilpotent exactly when its
characteristic polynomial is `X ^ n`. -/
theorem matrix_isNilpotent_iff_charpoly_eq_X_pow {K : Type*} [CommRing K] [IsReduced K]
    (A : Matrix ι ι K) :
    IsNilpotent A ↔ A.charpoly = Polynomial.X ^ Fintype.card ι := by
  constructor
  · intro h
    apply sub_eq_zero.mp
    ext k
    simp only [Polynomial.coeff_zero]
    exact isNilpotent_iff_eq_zero.mp
      (Polynomial.isNilpotent_iff.mp (A.isNilpotent_charpoly_sub_pow_of_isNilpotent h) k)
  · intro h
    exact ⟨Fintype.card ι, by simpa only [h, Polynomial.aeval_X_pow] using A.aeval_self_charpoly⟩

/-- Evaluating at one of the diagonal entries strictly lowers the total
diagonal degree of the characteristic polynomial determinant. -/
theorem totalDegree_eval_charpoly_diagonal {ν R : Type*} [CommRing R] [Nontrivial R]
    (label : ι → ν) (a : OffDiagonal ι → R) (i : ι) :
    ((matrixWithDiagonalVariables label a).charpoly.eval (X (label i))).totalDegree < Fintype.card ι := by
  classical
  let B := Matrix.scalar ι (X (label i) : MvPolynomial ν R) - matrixWithDiagonalVariables label a
  have hBdiag (j : ι) : B j j = X (label i) - X (label j) := by
    simp [B, Matrix.scalar_apply]
  have hBoff {j k : ι} (h : j ≠ k) : B j k = -C (a ⟨(j, k), h⟩) := by
    simp [B, Matrix.scalar_apply, h, matrixWithDiagonalVariables_offDiag]
  have hoff {j k : ι} (h : j ≠ k) : (B j k).totalDegree = 0 := by
    rw [hBoff h, totalDegree_neg, totalDegree_C]
  have hdeg (j k : ι) : (B j k).totalDegree ≤ 1 := by
    by_cases h : j = k
    · subst k
      rw [hBdiag]
      exact (totalDegree_sub _ _).trans (by simp)
    · rw [hoff h]
      exact Nat.zero_le 1
  rw [Matrix.eval_charpoly]
  change B.det.totalDegree < _
  rw [Matrix.det_apply']
  apply lt_of_le_of_lt (b := Fintype.card ι - 1)
  · apply totalDegree_finsetSum_le
    intro σ _
    let sign : ℤ := Equiv.Perm.sign σ
    change ((sign : MvPolynomial ν R) * ∏ j, B (σ j) j).totalDegree ≤ _
    by_cases hid : σ = Equiv.refl ι
    · have hz : (∏ j, B (σ j) j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hid, hBdiag])
      simp [hz]
    · have hmove : ∃ j, σ j ≠ j := by
        contrapose! hid
        exact Equiv.ext hid
      obtain ⟨j, hj⟩ := hmove
      have hsign : (sign : MvPolynomial ν R).totalDegree = 0 := by
        simpa only [map_intCast] using (totalDegree_C (σ := ν) (sign : R))
      apply (totalDegree_mul _ _).trans
      rw [hsign, zero_add]
      apply (totalDegree_finsetProd _ _).trans
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), hoff hj, add_zero]
      have hs := Finset.sum_le_sum (s := Finset.univ.erase j) (fun k _ ↦ hdeg (σ k) k)
      simpa [Finset.card_erase_of_mem (Finset.mem_univ j)] using hs
  · exact Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨i⟩) Nat.one_pos

/-- An integral ring extension cannot raise Krull dimension. -/
theorem ringKrullDim_le_of_integral_algebra (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.IsIntegral A B] : ringKrullDim B ≤ ringKrullDim A := by
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A B)) ?_
  intro p q hpq
  change p.asIdeal.under A < q.asIdeal.under A
  exact Ideal.IsIntegral.under_lt_under (R := A) ((PrimeSpectrum.asIdeal_lt_asIdeal p q).mpr hpq)

end QtSelection.Geometry.Punctual
