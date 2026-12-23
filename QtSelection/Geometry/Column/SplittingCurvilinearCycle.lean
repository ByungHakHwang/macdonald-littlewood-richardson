import QtSelection.Geometry.Column.CurvilinearChart
import QtSelection.Geometry.Column.CurvilinearCycle

/-!
# The ordered cycle of a general curvilinear column-chart point

For the chart point with equations `x = a(y)` and `b(y) = 0`, a distinct
ordered list of roots of `b` yields the cycle with coordinates `(a(r), r)`.
-/

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart MonomialChart.Representable MonomialChart.Atlas

universe u v

section OrderedRoots

open Polynomial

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

private theorem curvilinearCompanion_cycleForm_of_intertwines [IsDomain R]
    (b : Fin n → R) (r : ι → R) (hInj : Function.Injective r)
    (h : ∀ i, (curvilinearMonicPolynomial R b).eval (r i) = 0)
    (X D : Matrix ι ι R)
    (hX : SemiconjBy (LinearMap.toMatrixAlgEquiv' (rootEvaluation R e r)) X D) :
    CycleForm.form X (LinearMap.toMatrixAlgEquiv' (curvilinearCompanion R e b)) =
      CycleForm.form D (Matrix.diagonal r) := by
  let L := LinearMap.toMatrixAlgEquiv' (rootEvaluation R e r)
  let Y := LinearMap.toMatrixAlgEquiv' (curvilinearCompanion R e b)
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
  have hPencil (x y : Matrix ι ι R) : CycleForm.pencil x y =
      (MvPolynomial.X false : MvPolynomial Bool R) • x.map C +
        (MvPolynomial.X true : MvPolynomial Bool R) • y.map C := by
    ext i j
    rfl
  have hInter : CycleForm.pencil D (Matrix.diagonal r) * L.map C = L.map C * CycleForm.pencil X Y := by
    rw [hPencil, hPencil]
    change L * X = D * L at hX
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, hY, hX]
  exact (Matrix.charpoly_eq_of_mul_eq_mul hLC hInter).symm

/-- The horizontal operator given by a polynomial in the companion takes its
root-evaluated values in the diagonal description of the cycle. -/
theorem curvilinearCompanion_polynomial_cycleForm [IsDomain R] (a b : Fin n → R)
    (r : ι → R) (hInj : Function.Injective r)
    (h : ∀ i, (curvilinearMonicPolynomial R b).eval (r i) = 0) :
    CycleForm.form (LinearMap.toMatrixAlgEquiv'
      (curvilinearPolynomialOperator R a (curvilinearCompanion R e b)))
      (LinearMap.toMatrixAlgEquiv' (curvilinearCompanion R e b)) =
      CycleForm.form (Matrix.diagonal fun i ↦ (curvilinearPolynomial R a).eval (r i))
        (Matrix.diagonal r) := by
  let L := rootEvaluation R e r
  let Y := curvilinearCompanion R e b
  let D := Matrix.toLinAlgEquiv' (Matrix.diagonal r)
  have hY : SemiconjBy L Y D := rootEvaluation_y_commutes R e b r h
  have hX : SemiconjBy L (curvilinearPolynomialOperator R a Y)
      (curvilinearPolynomialOperator R a D) := by
    change L * (∑ i : Fin n, a i • Y ^ i.val) = (∑ i : Fin n, a i • D ^ i.val) * L
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (hY.pow_right i.val).smul_right (a i)
  have hDiagonal : LinearMap.toMatrixAlgEquiv' (curvilinearPolynomialOperator R a D) =
      Matrix.diagonal (fun i ↦ (curvilinearPolynomial R a).eval (r i)) := by
    simp only [D, curvilinearPolynomialOperator, map_sum, map_smul, map_pow,
      LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv', Matrix.diagonal_pow, ← Matrix.diagonal_smul]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.sum_apply, curvilinearPolynomial, eval_finsetSum, smul_eq_mul]
    · simp [Matrix.sum_apply, hij]
  apply curvilinearCompanion_cycleForm_of_intertwines R e b r hInj h
  rw [← hDiagonal]
  exact hX.map (LinearMap.toMatrixAlgEquiv' (R := R) (n := ι))

end OrderedRoots

variable {n : ℕ} (hn : 0 < n)
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra S R]

private abbrev columnIndexAt (_ : Type u) (n : ℕ) : FerrersIndex.{u} n := curvilinearColumnIndex n
private abbrev columnLabelsAt (_ : Type u) (n : ℕ) : Type u := OrderedLabel.{u} n

local notation "D" => columnIndexAt R n
local notation "E" => (curvilinearColumnOrdering n : columnLabelsAt R n ≃ Fin n)
local notation "B" => curvilinearBasis R E

/-- The operators of the actual column chart with prescribed horizontal and monic relations. -/
def curvilinearColumnPolynomialOperators (a b : Fin n → R) :
    Operators (Pi.basisFun R (OrderedLabel.{u} n)) (ferrersWords D) where
  x := curvilinearPolynomialOperator R a (curvilinearCompanion R E b)
  y := curvilinearCompanion R E b
  vector := B (curvilinearFirst hn)
  commute := curvilinearPolynomialOperator_commute R _ _
  word_eq i := by
    rw [ferrersWords_curvilinearColumn]
    simp only [curvilinearWords, pow_zero, one_mul]
    simpa only [curvilinearBasis_apply, Equiv.symm_apply_apply] using
      curvilinearCompanion_pow_first R E b hn (E i)

/-- Evaluate the actual column chart on `x = a(y)` and the companion relation for `y`. -/
def curvilinearColumnPolynomialPoint (a b : Fin n → R) :
    CoordinateRing S (ferrersWords D) →ₐ[S] R :=
  homOfPoint (MatrixPoint.ofOperators (curvilinearColumnPolynomialOperators hn a b))

private theorem curvilinearColumnPolynomialPoint_matrix (a b : Fin n → R) :
    pointOfHom (curvilinearColumnPolynomialPoint (S := S) hn a b) =
      MatrixPoint.ofOperators (curvilinearColumnPolynomialOperators hn a b) :=
  pointOfHom_homOfPoint _

/-- The first column of the horizontal operator is the prescribed coefficient list. -/
theorem curvilinearColumnPolynomialPoint_x_first (a b : Fin n → R) (i : Fin n) :
    (pointOfHom (curvilinearColumnPolynomialPoint (S := S) hn a b)).x
      ((E).symm i) ((E).symm (curvilinearFirst hn)) = a i := by
  rw [curvilinearColumnPolynomialPoint_matrix]
  change LinearMap.toMatrixAlgEquiv'
    (curvilinearPolynomialOperator R a (curvilinearCompanion R E b)) _ _ = _
  rw [LinearMap.toMatrixAlgEquiv'_apply, ← Pi.basisFun_apply, ← curvilinearBasis_apply]
  rw [curvilinearPolynomialOperator_on_first R E a _ _ (curvilinearCompanion_pow_first R E b hn)]
  rw [← curvilinearBasis_coords R E ((B).equivFun.symm a) i, LinearEquiv.apply_symm_apply]

/-- The negative of the last companion column is the prescribed monic-relation coefficient list. -/
theorem curvilinearColumnPolynomialPoint_neg_y_last (a b : Fin n → R) (i : Fin n) :
    -(pointOfHom (curvilinearColumnPolynomialPoint (S := S) hn a b)).y
      ((E).symm i) ((E).symm (curvilinearLast hn)) = b i := by
  rw [curvilinearColumnPolynomialPoint_matrix]
  change -LinearMap.toMatrixAlgEquiv' (curvilinearCompanion R E b) _ _ = _
  rw [LinearMap.toMatrixAlgEquiv'_apply, ← Pi.basisFun_apply, ← curvilinearBasis_apply,
    curvilinearCompanion_last, Pi.neg_apply, neg_neg]
  rw [← curvilinearBasis_coords R E ((B).equivFun.symm b) i, LinearEquiv.apply_symm_apply]

/-- The actual chart cycle evaluates the horizontal polynomial at each ordered root. -/
theorem curvilinearColumnPolynomialPoint_cycleForm [IsDomain R] (a b : Fin n → R)
    (r : OrderedLabel.{u} n → R) (hInj : Function.Injective r)
    (hRoots : ∀ i, (curvilinearMonicPolynomial R b).eval (r i) = 0) :
    (pointOfHom (curvilinearColumnPolynomialPoint (S := S) hn a b)).cycleForm =
      orderedPointForm (fun i ↦ ((curvilinearPolynomial R a).eval (r i), r i)) := by
  rw [curvilinearColumnPolynomialPoint_matrix, MatrixPoint.cycleForm, orderedPointForm_eq_diagonal]
  exact curvilinearCompanion_polynomial_cycleForm R E a b r hInj hRoots

/-- The chart map and ordered root map have equal characteristic coefficients. -/
theorem curvilinearColumnPolynomialPoint_compatible [IsDomain R] (a b : Fin n → R)
    (r : OrderedLabel.{u} n → R) (hInj : Function.Injective r)
    (hRoots : ∀ i, (curvilinearMonicPolynomial R b).eval (r i) = 0) :
    (curvilinearColumnPolynomialPoint (S := S) hn a b).toRingHom.comp
        (cycleCoefficientHom S n (ferrersWords D)).toRingHom =
      (orderedPointEval S (fun i ↦ ((curvilinearPolynomial R a).eval (r i), r i))).toRingHom.comp
        (orderedCycleCoefficientHom S n).toRingHom := by
  have he : (curvilinearColumnPolynomialPoint (S := S) hn a b).comp
        (cycleCoefficientHom S n (ferrersWords D)) =
      (orderedPointEval S (fun i ↦ ((curvilinearPolynomial R a).eval (r i), r i))).comp
        (orderedCycleCoefficientHom S n) := by
    rw [eval_cycleCoefficientHom, eval_orderedCycleCoefficientHom,
      curvilinearColumnPolynomialPoint_cycleForm hn (S := S) a b r hInj hRoots]
  exact congrArg AlgHom.toRingHom he

end QtSelection.Geometry.Column
