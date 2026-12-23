import QtSelection.Geometry.RowPolynomial.TangentDivisibility
import QtSelection.Geometry.CycleForm
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Characteristic polynomial of the horizontal coordinate on a row chart

Each row is the cyclic module of multiplication by its adjoined root.
The characteristic polynomial of multiplication by the horizontal coordinate
is the product of the row polynomials.
-/

noncomputable section

open Polynomial Module

namespace QtSelection.Geometry.RowPolynomials

/-- The matrix of multiplication by the adjoined root in the standard row basis. -/
def rowXMatrix {R : Type*} [CommRing R] {F : R[X]} (hF : F.Monic) :
    Matrix (Fin F.natDegree) (Fin F.natDegree) R :=
  LinearMap.toMatrix (AdjoinRoot.powerBasisAux' hF) (AdjoinRoot.powerBasisAux' hF)
    (Algebra.lmul R (AdjoinRoot F) (AdjoinRoot.root F))

/-- Multiplication by the cyclic generator on one monic row has the row polynomial
as its characteristic polynomial. This includes rows of degree zero. -/
theorem charpoly_rowXMatrix {R : Type*} [CommRing R] [Nontrivial R]
    {F : R[X]} (hF : F.Monic) : (rowXMatrix hF).charpoly = F := by
  let B := AdjoinRoot.powerBasisAux' hF
  let _ := Module.Free.of_basis B
  let _ := Module.Finite.of_basis B
  let L := Algebra.lmul R (AdjoinRoot F) (AdjoinRoot.root F)
  change (LinearMap.toMatrix B B L).charpoly = F
  rw [LinearMap.charpoly_toMatrix]
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le hF (LinearMap.charpoly_monic L)
  · rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
    exact Algebra.aeval_self_charpoly_lmul (AdjoinRoot.root F)
  · rw [LinearMap.charpoly_natDegree, Module.finrank_eq_card_basis B, Fintype.card_fin]

private theorem charpoly_blockDiagonal' {R ι : Type*} [CommRing R] [Fintype ι] [LinearOrder ι]
    {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (A : ∀ i, Matrix (d i) (d i) R) :
    (Matrix.blockDiagonal' A).charpoly = ∏ i, (A i).charpoly := by
  classical
  have hc : (Matrix.blockDiagonal' A).charmatrix = Matrix.blockDiagonal' (fun i ↦ (A i).charmatrix) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst j
      by_cases hab : a = b
      · subst b
        rw [Matrix.charmatrix_apply_eq, Matrix.blockDiagonal'_apply_eq,
          Matrix.blockDiagonal'_apply_eq, Matrix.charmatrix_apply_eq]
      · have hs : (⟨i, a⟩ : Sigma d) ≠ ⟨i, b⟩ := fun h ↦ hab (Sigma.mk.inj h).2.eq
        rw [Matrix.charmatrix_apply_ne _ _ _ hs, Matrix.blockDiagonal'_apply_eq,
          Matrix.blockDiagonal'_apply_eq, Matrix.charmatrix_apply_ne _ _ _ hab]
    · have hs : (⟨i, a⟩ : Sigma d) ≠ ⟨j, b⟩ := fun h ↦ hij (congrArg Sigma.fst h)
      rw [Matrix.charmatrix_apply_ne _ _ _ hs, Matrix.blockDiagonal'_apply_ne _ _ _ hij,
        Matrix.blockDiagonal'_apply_ne _ _ _ hij, map_zero, neg_zero]
  rw [Matrix.charpoly, hc, (Matrix.blockTriangular_blockDiagonal' _).det_fintype]
  apply Finset.prod_congr rfl
  intro i _
  let e : d i ≃ {s : Sigma d // s.1 = i} :=
    { toFun := fun a ↦ ⟨⟨i, a⟩, rfl⟩
      invFun := fun s ↦ s.prop ▸ s.val.2
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨⟨j, a⟩, h⟩
        change j = i at h
        subst j
        rfl }
  rw [← Matrix.det_reindex_self e.symm, Matrix.charpoly]
  congr 1
  ext a b : 1
  change Matrix.blockDiagonal' (fun k ↦ (A k).charmatrix) ⟨i, a⟩ ⟨i, b⟩ = _
  rw [Matrix.blockDiagonal'_apply_eq]

variable {R : Type*} [CommRing R] {height : ℕ} (D : RowPolynomials R height)

/-- The matrix for multiplication by the horizontal coordinate in the plane quotient. -/
def xMatrix :
    Matrix (Σ i : Fin height, Fin (D.polynomial i).natDegree)
      (Σ i : Fin height, Fin (D.polynomial i).natDegree) R :=
  LinearMap.toMatrix D.planeQuotientBasis D.planeQuotientBasis
    (Algebra.lmul R (MvPolynomial (Fin 2) R ⧸ D.planeIdeal)
      (Ideal.Quotient.mk D.planeIdeal (MvPolynomial.X (0 : Fin 2))))

set_option backward.isDefEq.respectTransparency false in
private theorem xMatrix_eq_blockDiagonal' : D.xMatrix =
    Matrix.blockDiagonal' (fun i : Fin height ↦ rowXMatrix (D.monic i)) := by
  classical
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [xMatrix, LinearMap.toMatrix_apply, planeQuotientBasis_apply,
    planeQuotientBasis, Module.Basis.map_repr, quotientBasis, Module.Basis.map_repr]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_symm, Pi.basis_repr]
  change (AdjoinRoot.powerBasisAux' (D.monic i)).repr
    (D.quotientEquiv (D.planeQuotientEquiv
      ((Ideal.Quotient.mk D.planeIdeal (MvPolynomial.X (0 : Fin 2))) *
        Ideal.Quotient.mk D.planeIdeal
          (MvPolynomial.X (0 : Fin 2) ^ (b : ℕ) * MvPolynomial.X (1 : Fin 2) ^ (j : ℕ)))) i) a = _
  rw [← map_mul, planeQuotientEquiv, Ideal.quotientEquivAlg_mk, quotientEquiv_mk, coeffRows_apply]
  rw [map_mul, map_mul, map_pow, map_pow, planeEquiv_X_zero, planeEquiv_X_one,
    ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.coeff_monomial]
  by_cases hij : j = i
  · subst j
    simp only [Matrix.blockDiagonal'_apply_eq, rowXMatrix, LinearMap.toMatrix_apply]
    have hB : AdjoinRoot.powerBasisAux' (D.monic i) b =
        AdjoinRoot.root (D.polynomial i) ^ (b : ℕ) :=
      (AdjoinRoot.powerBasis' (D.monic i)).basis_eq_pow b
    rw [hB, ← AdjoinRoot.mk_X, ← map_pow, ite_true, map_mul]
    rfl
  · rw [ite_eq_right (fun h ↦ hij (Fin.ext h)), map_zero, map_zero, Finsupp.zero_apply,
      Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hij)]

/-- Multiplication by x on the plane quotient has characteristic polynomial equal to
the product of all its monic rows. -/
theorem charpoly_xMatrix [Nontrivial R] : D.xMatrix.charpoly = ∏ i : Fin height, D.polynomial i := by
  rw [xMatrix_eq_blockDiagonal', charpoly_blockDiagonal']
  exact Finset.prod_congr rfl fun i _ ↦ charpoly_rowXMatrix (D.monic i)

/-- The actual cycle form in the standard basis of the plane row chart. -/
def chartCycleForm : Polynomial (MvPolynomial Bool R) :=
  let y := LinearMap.toMatrix D.planeQuotientBasis D.planeQuotientBasis
    (Algebra.lmul R (MvPolynomial (Fin 2) R ⧸ D.planeIdeal)
      (Ideal.Quotient.mk D.planeIdeal (MvPolynomial.X (1 : Fin 2))))
  CycleForm.form D.xMatrix y

/-- The horizontal projection of the plane cycle form is the total monic row product. -/
theorem chartCycleForm_map_horizontal [Nontrivial R] :
    D.chartCycleForm.map (MvPolynomial.eval fun b : Bool ↦ if b then 0 else 1) =
      D.rowProduct (Finset.range height) := by
  rw [chartCycleForm, CycleForm.form, ← Matrix.charpoly_map, rowProduct,
    ← Fin.prod_univ_eq_prod_range]
  rw [← D.charpoly_xMatrix]
  congr 1
  ext i j
  simp [CycleForm.pencil]

end QtSelection.Geometry.RowPolynomials
