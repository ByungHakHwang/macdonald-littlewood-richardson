import QtSelection.Geometry.Column.CurvilinearOperators
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Ordered cycles for the constant-horizontal curvilinear family

Evaluation at pairwise distinct roots intertwines the companion and the
vertical diagonal matrix. Over the polynomial domain of universal ordered
roots this compares the two pencils without inverting the Vandermonde.
-/

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart MonomialChart.Representable MonomialChart.Atlas
open Polynomial

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable (R : Type v) [CommRing R] (e : ι ≃ Fin n)
local notation "B" => curvilinearBasis R e
local notation "End" => Module.End R (ι → R)

private def rootEvaluation (r : ι → R) : End :=
  (B).constr R fun j i ↦ r i ^ j.val

omit [DecidableEq ι] in
private theorem rootEvaluation_basis (r : ι → R) (j : Fin n) :
    rootEvaluation R e r (B j) = fun i ↦ r i ^ j.val :=
  (B).constr_basis R _ j

private theorem rootEvaluation_y_commutes (b : Fin n → R) (r : ι → R)
    (h : ∀ i, (curvilinearMonicPolynomial R b).eval (r i) = 0) :
    rootEvaluation R e r * curvilinearCompanion R e b =
      Matrix.toLinAlgEquiv' (Matrix.diagonal r) * rootEvaluation R e r := by
  apply (B).ext
  intro j
  rw [Module.End.mul_apply, Module.End.mul_apply, rootEvaluation_basis, curvilinearCompanion_basis]
  funext i
  rw [Matrix.toLinAlgEquiv'_apply, Matrix.mulVec_diagonal]
  by_cases hj : j.val + 1 < n
  · rw [dite_eq_left hj, rootEvaluation_basis]
    exact pow_succ' (r i) j.val
  · rw [dite_eq_right hj, map_neg, Module.Basis.equivFun_symm_apply, map_sum]
    simp only [map_smul, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rootEvaluation_basis]
    have hj' : j.val + 1 = n := by have := j.isLt; omega
    have hi := h i
    simp only [curvilinearMonicPolynomial, curvilinearPolynomial, eval_add, eval_pow, eval_X,
      eval_finsetSum, eval_mul, eval_C] at hi
    rw [← pow_succ', hj']
    exact (eq_neg_of_add_eq_zero_left hi).symm

private theorem rootEvaluation_matrix (r : ι → R) :
    LinearMap.toMatrixAlgEquiv' (rootEvaluation R e r) =
      (Matrix.vandermonde (r ∘ e.symm)).submatrix e e := by
  ext i j
  rw [LinearMap.toMatrixAlgEquiv'_apply]
  have hb : (B) (e j) = Pi.single j (1 : R) := by simp
  rw [← hb, rootEvaluation_basis]
  simp [Matrix.vandermonde, Matrix.submatrix_apply]

/-- The scalar-horizontal family has the cycle of its ordered roots. -/
theorem curvilinearCompanion_scalar_cycleForm [IsDomain R] (z : R) (b : Fin n → R)
    (r : ι → R) (hInj : Function.Injective r)
    (h : ∀ i, (curvilinearMonicPolynomial R b).eval (r i) = 0) :
    CycleForm.form (Matrix.scalar ι z) (LinearMap.toMatrixAlgEquiv' (curvilinearCompanion R e b)) =
      CycleForm.form (Matrix.scalar ι z) (Matrix.diagonal r) := by
  let L := LinearMap.toMatrixAlgEquiv' (rootEvaluation R e r)
  let Y := LinearMap.toMatrixAlgEquiv' (curvilinearCompanion R e b)
  let Z := Matrix.scalar ι z
  let C := (MvPolynomial.C : R →+* MvPolynomial Bool R)
  have hL : L.det ≠ 0 := by
    change (LinearMap.toMatrixAlgEquiv' (rootEvaluation R e r)).det ≠ 0
    rw [rootEvaluation_matrix, Matrix.det_submatrix_equiv_self, Matrix.det_vandermonde_ne_zero_iff]
    exact hInj.comp e.symm.injective
  have hLC : (L.map C).det ≠ 0 := by
    change (C.mapMatrix L).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff _ (MvPolynomial.C_injective Bool R)).2 hL
  have hY : L * Y = Matrix.diagonal r * L := by
    have h' := congrArg (LinearMap.toMatrixAlgEquiv' (R := R) (n := ι))
      (rootEvaluation_y_commutes R e b r h)
    simpa only [map_mul, LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv'] using h'
  have hZ : L * Z = Z * L := (Matrix.scalar_comm z (Commute.all z) L).symm
  have hPencil (x y : Matrix ι ι R) : CycleForm.pencil x y =
      (MvPolynomial.X false : MvPolynomial Bool R) • x.map C +
        (MvPolynomial.X true : MvPolynomial Bool R) • y.map C := by
    ext i j
    rfl
  have hInter : CycleForm.pencil Z (Matrix.diagonal r) * L.map C = L.map C * CycleForm.pencil Z Y := by
    rw [hPencil, hPencil]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, hY, hZ]
  exact (Matrix.charpoly_eq_of_mul_eq_mul hLC hInter).symm

end QtSelection.Geometry.Column
