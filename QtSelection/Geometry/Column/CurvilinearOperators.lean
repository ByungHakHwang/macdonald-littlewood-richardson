import QtSelection.Geometry.MonomialChart.Representable
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# The vertical curvilinear chart

For the prescribed words `1, y, …, y^(n-1)`, multiplication by `y` is the
companion operator. Every commuting multiplication by `x` is uniquely a
polynomial of degree bounded by this list of powers.
-/

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart MonomialChart.Representable

universe u v

variable {ι : Type u} [Fintype ι] {n : ℕ}

/-- A fixed ordering of the chart words by their powers of `y`. -/
def curvilinearWords (e : ι ≃ Fin n) (i : ι) : ℕ × ℕ := (0, (e i).val)

variable (R : Type v) [CommRing R] (e : ι ≃ Fin n)

/-- The standard basis ordered by powers of `y`. -/
def curvilinearBasis : Module.Basis (Fin n) R (ι → R) := (Pi.basisFun R ι).reindex e

@[simp] theorem curvilinearBasis_apply (i : Fin n) :
    curvilinearBasis R e i = Pi.basisFun R ι (e.symm i) := by
  rw [curvilinearBasis, Module.Basis.reindex_apply]

local notation "B" => curvilinearBasis R e
local notation "V" => (ι → R)
local notation "End" => Module.End R V

/-- The constant word occupies the first index. -/
def curvilinearFirst (hn : 0 < n) : Fin n := ⟨0, hn⟩

/-- The largest prescribed power of `y`. -/
def curvilinearLast (hn : 0 < n) : Fin n := ⟨n - 1, by omega⟩

/-- Multiplication by `y` with monic relation `y^n + ∑ i, b i * y^i`. -/
def curvilinearCompanion (b : Fin n → R) : End :=
  (B).constr R fun i ↦ if h : i.val + 1 < n then B ⟨i.val + 1, h⟩ else -(B).equivFun.symm b

theorem curvilinearCompanion_basis (b : Fin n → R) (i : Fin n) :
    curvilinearCompanion R e b (B i) =
      if h : i.val + 1 < n then B ⟨i.val + 1, h⟩ else -(B).equivFun.symm b :=
  (B).constr_basis R _ i

@[simp] theorem curvilinearCompanion_last (b : Fin n → R) (hn : 0 < n) :
    curvilinearCompanion R e b (B (curvilinearLast hn)) = -(B).equivFun.symm b := by
  rw [curvilinearCompanion_basis, dite_eq_right (by simp [curvilinearLast]; omega)]

/-- The powers below the degree of the monic relation are the chart basis. -/
theorem curvilinearCompanion_pow_first (b : Fin n → R) (hn : 0 < n) (i : Fin n) :
    (curvilinearCompanion R e b ^ i.val) (B (curvilinearFirst hn)) = B i := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => simp [curvilinearFirst]
  | succ i ih =>
    have hi' : i < n := by omega
    change (curvilinearCompanion R e b ^ (i + 1)) (B (curvilinearFirst hn)) = B ⟨i+1, hi⟩
    rw [pow_succ', Module.End.mul_apply, ih hi', curvilinearCompanion_basis, dite_eq_left hi]

/-- Evaluation of the polynomial with coefficients `a` in an operator. -/
def curvilinearPolynomialOperator (a : Fin n → R) (Y : End) : End :=
  ∑ i, a i • Y ^ i.val

omit [Fintype ι] in
theorem curvilinearPolynomialOperator_commute (a : Fin n → R) (Y : End) :
    Commute (curvilinearPolynomialOperator R a Y) Y := by
  unfold curvilinearPolynomialOperator
  apply Commute.sum_left
  intro i _
  rw [Algebra.smul_def]
  have h : Commute (algebraMap R End (a i)) Y := Algebra.commutes (a i) Y
  exact h.mul_left ((Commute.refl Y).pow_left i.val)

theorem curvilinearPolynomialOperator_on_first (a : Fin n → R) (Y : End) (v : V)
    (h : ∀ i : Fin n, (Y ^ i.val) v = B i) :
    curvilinearPolynomialOperator R a Y v = (B).equivFun.symm a := by
  rw [curvilinearPolynomialOperator, LinearMap.sum_apply, Module.Basis.equivFun_symm_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.smul_apply, h i]

/-- The coefficients of the polynomial specifying `x` and of the monic
polynomial specifying the relation for `y`. -/
abbrev CurvilinearCoefficients := (Fin n → R) × (Fin n → R)

variable (hn : 0 < n)

local notation "O" => Operators (Pi.basisFun R ι) (curvilinearWords e)
local notation "first" => B (curvilinearFirst hn)
local notation "last" => B (curvilinearLast hn)

/-- Every choice of the two coefficient lists gives commuting chart operators. -/
def curvilinearOperatorsOfCoefficients (a : CurvilinearCoefficients (n := n) R) : O where
  y := curvilinearCompanion R e a.2
  x := curvilinearPolynomialOperator R a.1 (curvilinearCompanion R e a.2)
  vector := first
  commute := curvilinearPolynomialOperator_commute R _ _
  word_eq i := by
    simp only [curvilinearWords, pow_zero, one_mul]
    simpa only [curvilinearBasis_apply, Equiv.symm_apply_apply] using
      curvilinearCompanion_pow_first R e a.2 hn (e i)

/-- Read the two coefficient lists from the image of the first basis element
under `x` and the image of the last basis element under `y`. -/
def curvilinearOperatorCoefficients (D : O) : CurvilinearCoefficients (n := n) R :=
  ((B).equivFun (D.x first), -(B).equivFun (D.y last))

private theorem curvilinearOperators_vector (D : O) : D.vector = first := by
  have h := D.word_eq (e.symm (curvilinearFirst hn))
  simpa only [curvilinearWords, Equiv.apply_symm_apply, curvilinearFirst, pow_zero, one_mul,
    Module.End.one_apply, curvilinearBasis_apply] using h

private theorem curvilinearOperators_pow_first (D : O) (i : Fin n) :
    (D.y ^ i.val) first = B i := by
  have h := D.word_eq (e.symm i)
  simpa only [curvilinearWords, Equiv.apply_symm_apply, pow_zero, one_mul,
    curvilinearOperators_vector R e hn D, curvilinearBasis_apply] using h

/-- The original vertical operator is the companion of the read-off monic relation. -/
theorem curvilinearOperators_y_eq_companion (D : O) :
    D.y = curvilinearCompanion R e (curvilinearOperatorCoefficients R e hn D).2 := by
  apply (B).ext
  intro i
  rw [curvilinearCompanion_basis]
  by_cases hi : i.val + 1 < n
  · rw [dite_eq_left hi, ← curvilinearOperators_pow_first R e hn D i, ← Module.End.mul_apply,
      ← pow_succ']
    exact curvilinearOperators_pow_first R e hn D ⟨i.val + 1, hi⟩
  · rw [dite_eq_right hi]
    have hlast : i = curvilinearLast hn := Fin.ext (by have := i.isLt; simp [curvilinearLast]; omega)
    subst i
    change D.y last = -(B).equivFun.symm (-(B).equivFun (D.y last))
    rw [map_neg, LinearEquiv.symm_apply_apply, neg_neg]

/-- The original horizontal operator is the polynomial in `y` read off from
its first column. -/
theorem curvilinearOperators_x_eq_polynomial (D : O) :
    D.x = curvilinearPolynomialOperator R (curvilinearOperatorCoefficients R e hn D).1 D.y := by
  let P := curvilinearPolynomialOperator R (curvilinearOperatorCoefficients R e hn D).1 D.y
  change D.x = P
  have hFirst : P first = D.x first := by
    rw [curvilinearPolynomialOperator_on_first R e _ _ _ (curvilinearOperators_pow_first R e hn D)]
    exact (B).equivFun.symm_apply_apply _
  have hP : Commute P D.y := curvilinearPolynomialOperator_commute R _ _
  apply (B).ext
  intro i
  rw [← curvilinearOperators_pow_first R e hn D i, ← Module.End.mul_apply,
    (D.commute.pow_right i.val).eq, Module.End.mul_apply, ← hFirst, ← Module.End.mul_apply,
    ← (hP.pow_right i.val).eq, Module.End.mul_apply]

/-- The curvilinear chart operators are equivalent to the two coefficient
lists, over any commutative ring. -/
def curvilinearOperatorEquiv : CurvilinearCoefficients (n := n) R ≃ O where
  toFun := curvilinearOperatorsOfCoefficients R e hn
  invFun := curvilinearOperatorCoefficients R e hn
  left_inv a := by
    apply Prod.ext
    · change (B).equivFun (curvilinearPolynomialOperator R a.1 (curvilinearCompanion R e a.2) first) = a.1
      rw [curvilinearPolynomialOperator_on_first R e _ _ _ (curvilinearCompanion_pow_first R e _ hn),
        LinearEquiv.apply_symm_apply]
    · change -(B).equivFun (curvilinearCompanion R e a.2 last) = a.2
      rw [curvilinearCompanion_last, map_neg, LinearEquiv.apply_symm_apply, neg_neg]
  right_inv D := by
    have hx := curvilinearOperators_x_eq_polynomial R e hn D
    have hy := curvilinearOperators_y_eq_companion R e hn D
    apply Operators.ext_data
    · change curvilinearPolynomialOperator R _ (curvilinearCompanion R e _) = D.x
      rw [← hy]
      exact hx.symm
    · exact hy.symm
    · exact (curvilinearOperators_vector R e hn D).symm

/-- The corresponding equivalence of affine chart homomorphisms with pairs
of coefficient lists. -/
def curvilinearChartHomEquiv [DecidableEq ι] (S : Type*) [CommRing S] [Algebra S R] :
    (CoordinateRing S (curvilinearWords e) →ₐ[S] R) ≃ CurvilinearCoefficients (n := n) R :=
  homEquivMatrixPoint.trans (MatrixPoint.equivOperators.trans (curvilinearOperatorEquiv R e hn).symm)

theorem curvilinearBasis_coords (v : V) (i : Fin n) :
    (B).equivFun v i = v (e.symm i) := by
  rw [Module.Basis.equivFun_apply, curvilinearBasis, Module.Basis.repr_reindex_apply, Pi.basisFun_repr]

section Natural

variable [DecidableEq ι] (S : Type*) [CommRing S] [Algebra S R]

/-- The horizontal coefficients are the first column of the `x` matrix. -/
theorem curvilinearChartHomEquiv_left (f : CoordinateRing S (curvilinearWords e) →ₐ[S] R)
    (i : Fin n) :
    (curvilinearChartHomEquiv R e hn S f).1 i =
      (pointOfHom f).x (e.symm i) (e.symm (curvilinearFirst hn)) := by
  change (B).equivFun ((pointOfHom f).toOperators.x first) i = _
  simp only [curvilinearBasis_coords, curvilinearBasis_apply, Pi.basisFun_apply,
    MatrixPoint.toOperators, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec_single_one, Matrix.col_apply]

/-- The monic-relation coefficients are the negative of the last column of `y`. -/
theorem curvilinearChartHomEquiv_right (f : CoordinateRing S (curvilinearWords e) →ₐ[S] R)
    (i : Fin n) :
    (curvilinearChartHomEquiv R e hn S f).2 i =
      -(pointOfHom f).y (e.symm i) (e.symm (curvilinearLast hn)) := by
  change (-(B).equivFun ((pointOfHom f).toOperators.y last)) i = _
  simp only [Pi.neg_apply, curvilinearBasis_coords, curvilinearBasis_apply, Pi.basisFun_apply,
    MatrixPoint.toOperators, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec_single_one, Matrix.col_apply]

/-- Changing coefficients sends both lists entrywise along the base map. -/
theorem curvilinearChartHomEquiv_natural {T : Type*} [CommRing T] [Algebra S T]
    (f : CoordinateRing S (curvilinearWords e) →ₐ[S] R) (g : R →ₐ[S] T) :
    curvilinearChartHomEquiv T e hn S (g.comp f) =
      (fun i ↦ g ((curvilinearChartHomEquiv R e hn S f).1 i),
        fun i ↦ g ((curvilinearChartHomEquiv R e hn S f).2 i)) := by
  apply Prod.ext <;> funext i
  · simp only [curvilinearChartHomEquiv_left, pointOfHom_comp, MatrixPoint.map, Matrix.map_apply]
    rfl
  · simp only [curvilinearChartHomEquiv_right, pointOfHom_comp, MatrixPoint.map, Matrix.map_apply, map_neg]
    rfl

end Natural

open Polynomial

/-- A polynomial specified by its `n` lower coefficients. -/
def curvilinearPolynomial (a : Fin n → R) : R[X] := ∑ i, C (a i) * X ^ i.val

/-- The monic relation attached to the last column of the companion. -/
def curvilinearMonicPolynomial (b : Fin n → R) : R[X] := X ^ n + curvilinearPolynomial R b

theorem curvilinearPolynomial_degree_lt (a : Fin n → R) : (curvilinearPolynomial R a).degree < n :=
  Polynomial.degree_sum_fin_lt a

theorem curvilinearMonicPolynomial_monic (b : Fin n → R) : (curvilinearMonicPolynomial R b).Monic :=
  Polynomial.monic_X_pow_add (curvilinearPolynomial_degree_lt R b)

theorem curvilinearPolynomial_map {R A : Type*} [CommRing R] [CommRing A]
    (a : Fin n → R) (f : R →+* A) :
    (curvilinearPolynomial R a).map f = curvilinearPolynomial A (f ∘ a) := by
  simp only [curvilinearPolynomial, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Function.comp_apply]

theorem curvilinearMonic_map {R A : Type*} [CommRing R] [CommRing A]
    (a : Fin n → R) (f : R →+* A) :
    (curvilinearMonicPolynomial R a).map f = curvilinearMonicPolynomial A (f ∘ a) := by
  simp only [curvilinearMonicPolynomial, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    curvilinearPolynomial_map]

omit [Fintype ι] in
theorem curvilinearPolynomial_aeval (a : Fin n → R) (Y : End) :
    Polynomial.aeval Y (curvilinearPolynomial R a) = curvilinearPolynomialOperator R a Y := by
  simp [curvilinearPolynomial, curvilinearPolynomialOperator, Algebra.smul_def]

theorem curvilinearCompanion_pow_n (b : Fin n → R) :
    (curvilinearCompanion R e b ^ n) first = -(B).equivFun.symm b := by
  let Y := curvilinearCompanion R e b
  calc
    (Y ^ n) first = Y ((Y ^ (n - 1)) first) := by
      rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
    _ = -(B).equivFun.symm b := by
      rw [show n - 1 = (curvilinearLast hn).val from rfl, curvilinearCompanion_pow_first R e b hn,
        curvilinearCompanion_last]

/-- The characteristic polynomial of the companion is its monic relation. -/
theorem curvilinearCompanion_charpoly (hn : 0 < n) (b : Fin n → R) :
    (curvilinearCompanion R e b).charpoly = curvilinearMonicPolynomial R b := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  let Y := curvilinearCompanion R e b
  let c : Fin n → R := fun i ↦ Y.charpoly.coeff i.val
  have hdeg : Y.charpoly.natDegree = n := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_eq_card_basis (B), Fintype.card_fin]
  have hChar : Y.charpoly = curvilinearMonicPolynomial R c := by
    conv_lhs => rw [(LinearMap.charpoly_monic Y).as_sum, hdeg]
    rw [curvilinearMonicPolynomial, curvilinearPolynomial]
    exact congrArg ((X ^ n) + ·)
      (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ C (Y.charpoly.coeff i) * X ^ i) n).symm
  have hEval : Polynomial.aeval Y (curvilinearMonicPolynomial R c) (B (curvilinearFirst hn)) = 0 := by
    rw [← hChar, LinearMap.aeval_self_charpoly, LinearMap.zero_apply]
  rw [curvilinearMonicPolynomial, map_add, map_pow, Polynomial.aeval_X, curvilinearPolynomial_aeval,
    LinearMap.add_apply, curvilinearCompanion_pow_n R e hn b,
    curvilinearPolynomialOperator_on_first R e c Y (B (curvilinearFirst hn)) (curvilinearCompanion_pow_first R e b hn),
    neg_add_eq_sub, sub_eq_zero] at hEval
  rw [hChar, (B).equivFun.symm.injective hEval]

end QtSelection.Geometry.Column
