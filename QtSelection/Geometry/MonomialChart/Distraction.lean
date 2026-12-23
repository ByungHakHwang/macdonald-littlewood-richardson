import QtSelection.Geometry.MonomialTangent.Basis
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Newton polynomials on a diagram grid

The point indexed by `(i,j)` has coordinates `(a j * u, b i * u)`.
Newton polynomials on this grid have triangular evaluation, with nonzero
diagonal when the coordinate sequences are injective and `u` is nonzero.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Distraction

open MvPolynomial YoungDiagram MonomialTangent
open scoped Matrix

variable {R : Type*} [CommRing R]

/-- The two coordinates of the point indexed by a row and a column. -/
def gridPoint (u : R) (a b : ℕ → R) (c : ℕ × ℕ) : Fin 2 → R :=
  fun i ↦ if i = 0 then a c.2 * u else b c.1 * u

@[simp] theorem gridPoint_zero (u : R) (a b : ℕ → R) (c : ℕ × ℕ) :
    gridPoint u a b c 0 = a c.2 * u := by
  simp [gridPoint]

@[simp] theorem gridPoint_one (u : R) (a b : ℕ → R) (c : ℕ × ℕ) :
    gridPoint u a b c 1 = b c.1 * u := by
  simp [gridPoint]

/-- Product of the Newton factors preceding the specified cell. -/
def newton (u : R) (a b : ℕ → R) (c : ℕ × ℕ) : MvPolynomial (Fin 2) R :=
  (∏ j ∈ Finset.range c.2, (X 0 - C (a j * u))) *
  (∏ i ∈ Finset.range c.1, (X 1 - C (b i * u)))

theorem eval_newton (u : R) (a b : ℕ → R) (p c : ℕ × ℕ) :
    eval (gridPoint u a b p) (newton u a b c) =
      (∏ j ∈ Finset.range c.2, (a p.2 * u - a j * u)) *
      (∏ i ∈ Finset.range c.1, (b p.1 * u - b i * u)) := by
  simp only [newton, map_mul, map_prod, map_sub, eval_X, eval_C, gridPoint_zero, gridPoint_one]

/-- Moving before the Newton index in either coordinate makes an evaluation zero. -/
theorem eval_newton_eq_zero_of_lt (u : R) (a b : ℕ → R) {p c : ℕ × ℕ}
    (h : p.1 < c.1 ∨ p.2 < c.2) : eval (gridPoint u a b p) (newton u a b c) = 0 := by
  rw [eval_newton]
  rcases h with h | h
  · rw [Finset.prod_eq_zero (Finset.mem_range.mpr h) (sub_self (b p.1 * u)), mul_zero]
  · rw [Finset.prod_eq_zero (Finset.mem_range.mpr h) (sub_self (a p.2 * u)), zero_mul]

/-- Each Newton polynomial is nonzero at its own point. -/
theorem eval_newton_self_ne_zero [IsDomain R] {u : R} (hu : u ≠ 0) {a b : ℕ → R}
    (ha : Function.Injective a) (hb : Function.Injective b) (c : ℕ × ℕ) :
    eval (gridPoint u a b c) (newton u a b c) ≠ 0 := by
  rw [eval_newton]
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [sub_ne_zero]
    exact fun h ↦ (Finset.mem_range.mp hj).ne (ha (mul_right_cancel₀ hu h)).symm
  · apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    rw [sub_ne_zero]
    exact fun h ↦ (Finset.mem_range.mp hi).ne (hb (mul_right_cancel₀ hu h)).symm

/-- Cells with the lexicographic order on the row and column coordinates. -/
abbrev OrderedCell (D : YoungDiagram) := {c : Lex (ℕ × ℕ) // ofLex c ∈ D}

/-- Forget the lexicographic order. -/
def cellOrderEquiv (D : YoungDiagram) : StandardCell D ≃ OrderedCell D where
  toFun c := ⟨toLex c.1, c.2⟩
  invFun c := ⟨ofLex c.1, c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (D : YoungDiagram) : Fintype (OrderedCell D) :=
  Fintype.ofEquiv (StandardCell D) (cellOrderEquiv D)

/-- Newton evaluation matrix, with point rows and polynomial columns. -/
def newtonMatrix (D : YoungDiagram) (u : R) (a b : ℕ → R) :
    Matrix (OrderedCell D) (OrderedCell D) R :=
  fun p c ↦ eval (gridPoint u a b (ofLex p.1)) (newton u a b (ofLex c.1))

theorem newtonMatrix_isLowerTriangular (D : YoungDiagram) (u : R) (a b : ℕ → R) :
    (newtonMatrix D u a b).IsLowerTriangular := by
  intro p c h
  change p.1 < c.1 at h
  have hp : (ofLex p.1).1 < (ofLex c.1).1 ∨
      (ofLex p.1).1 = (ofLex c.1).1 ∧ (ofLex p.1).2 < (ofLex c.1).2 := Prod.Lex.lt_iff.mp h
  exact eval_newton_eq_zero_of_lt u a b (hp.imp id And.right)

/-- The determinant of the Newton evaluation matrix is the product of its
diagonal evaluations. -/
theorem det_newtonMatrix (D : YoungDiagram) (u : R) (a b : ℕ → R) :
    (newtonMatrix D u a b).det = ∏ c : OrderedCell D,
      eval (gridPoint u a b (ofLex c.1)) (newton u a b (ofLex c.1)) :=
  Matrix.det_of_isLowerTriangular _ (newtonMatrix_isLowerTriangular D u a b)

theorem det_newtonMatrix_ne_zero [IsDomain R] (D : YoungDiagram) {u : R} (hu : u ≠ 0)
    {a b : ℕ → R} (ha : Function.Injective a) (hb : Function.Injective b) :
    (newtonMatrix D u a b).det ≠ 0 := by
  rw [det_newtonMatrix]
  exact Finset.prod_ne_zero_iff.mpr fun c _ ↦ eval_newton_self_ne_zero hu ha hb (ofLex c.1)

/-- Newton polynomials indexed outside the diagram vanish at every grid point
indexed inside the diagram. -/
theorem eval_newton_eq_zero_of_notMem (D : YoungDiagram) (u : R) (a b : ℕ → R)
    {p c : ℕ × ℕ} (hp : p ∈ D) (hc : c ∉ D) :
    eval (gridPoint u a b p) (newton u a b c) = 0 := by
  apply eval_newton_eq_zero_of_lt
  by_contra! h
  exact hc (D.up_left_mem h.1 h.2 hp)

/-- Simultaneous evaluation at all the points of the ordered diagram grid. -/
def gridEvaluation (D : YoungDiagram) (u : R) (a b : ℕ → R) :
    MvPolynomial (Fin 2) R →ₐ[R] (OrderedCell D → R) :=
  AlgHom.pi (fun p : OrderedCell D ↦ aeval (gridPoint u a b (ofLex p.1)))

@[simp] theorem gridEvaluation_apply (D : YoungDiagram) (u : R) (a b : ℕ → R)
    (f : MvPolynomial (Fin 2) R) (c : OrderedCell D) :
    gridEvaluation D u a b f c = eval (gridPoint u a b (ofLex c.1)) f := rfl

private theorem gridEvaluation_sum_newton (D : YoungDiagram) (u : R) (a b : ℕ → R)
    (v : OrderedCell D → R) :
    gridEvaluation D u a b (∑ c : OrderedCell D, v c • newton u a b (ofLex c.1)) =
      newtonMatrix D u a b *ᵥ v := by
  ext p
  simp only [gridEvaluation_apply, map_sum, smul_eq_C_mul, map_mul, eval_C, Matrix.mulVec,
    dotProduct, newtonMatrix, mul_comm]

/-- The inside Newton polynomials have independent evaluations over every
domain with a nonzero parameter and distinct coordinate values. -/
theorem linearIndependent_gridEvaluation_newton [IsDomain R] (D : YoungDiagram)
    {u : R} (hu : u ≠ 0) {a b : ℕ → R} (ha : Function.Injective a) (hb : Function.Injective b) :
    LinearIndependent R (fun c : OrderedCell D ↦ gridEvaluation D u a b (newton u a b (ofLex c.1))) := by
  rw [Fintype.linearIndependent_iff]
  intro v hv
  have hEvaluation : newtonMatrix D u a b *ᵥ v = 0 := by
    rw [← gridEvaluation_sum_newton, map_sum]
    simpa only [map_smul] using hv
  have hInject := Matrix.mulVec_injective_of_det_ne_zero (det_newtonMatrix_ne_zero D hu ha hb)
  have hv₀ : v = 0 := hInject (by rw [hEvaluation, Matrix.mulVec_zero])
  exact fun c ↦ congrFun hv₀ c

/-- Over a field, every function on the diagram grid is represented by
a polynomial, given by Newton interpolation. -/
theorem gridEvaluation_surjective {K : Type*} [Field K] (D : YoungDiagram)
    {u : K} (hu : u ≠ 0) {a b : ℕ → K} (ha : Function.Injective a) (hb : Function.Injective b) :
    Function.Surjective (gridEvaluation D u a b) := by
  intro v
  classical
  let M := newtonMatrix D u a b
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr (det_newtonMatrix_ne_zero D hu ha hb)
  refine ⟨∑ c : OrderedCell D, ((M⁻¹ *ᵥ v) c) • newton u a b (ofLex c.1), ?_⟩
  rw [gridEvaluation_sum_newton]
  change M *ᵥ (M⁻¹ *ᵥ v) = v
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]

/-- The polynomial ideal cut out by the Newton factors indexed outside the diagram. -/
def newtonIdeal (D : YoungDiagram) (u : R) (a b : ℕ → R) : Ideal (MvPolynomial (Fin 2) R) :=
  Ideal.span (newton u a b '' {c | c ∉ D})

theorem newtonIdeal_le_ker_gridEvaluation (D : YoungDiagram) (u : R) (a b : ℕ → R) :
    newtonIdeal D u a b ≤ RingHom.ker (gridEvaluation D u a b).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨c, hc, rfl⟩
  change gridEvaluation D u a b (newton u a b c) = 0
  ext p
  exact eval_newton_eq_zero_of_notMem D u a b p.2 hc

/-- Evaluate the Newton quotient at its grid points. -/
def quotientGridEvaluation (D : YoungDiagram) (u : R) (a b : ℕ → R) :
    (MvPolynomial (Fin 2) R ⧸ newtonIdeal D u a b) →ₐ[R] (OrderedCell D → R) :=
  Ideal.Quotient.liftₐ (newtonIdeal D u a b) (gridEvaluation D u a b)
    (fun _ hf ↦ newtonIdeal_le_ker_gridEvaluation D u a b hf)

@[simp] theorem quotientGridEvaluation_mk (D : YoungDiagram) (u : R) (a b : ℕ → R)
    (p : MvPolynomial (Fin 2) R) :
    quotientGridEvaluation D u a b (Ideal.Quotient.mk _ p) = gridEvaluation D u a b p := rfl

theorem linearIndependent_quotient_newton [IsDomain R] (D : YoungDiagram)
    {u : R} (hu : u ≠ 0) {a b : ℕ → R} (ha : Function.Injective a) (hb : Function.Injective b) :
    LinearIndependent R (fun c : OrderedCell D ↦
      Ideal.Quotient.mk (newtonIdeal D u a b) (newton u a b (ofLex c.1))) :=
  LinearIndependent.of_comp (quotientGridEvaluation D u a b).toLinearMap
    (linearIndependent_gridEvaluation_newton D hu ha hb)

@[simp] theorem newton_zero (a b : ℕ → R) (c : ℕ × ℕ) :
    newton 0 a b c = monomial (cellExponent c) 1 := by
  simp only [newton, mul_zero, map_zero, sub_zero, Finset.prod_const, Finset.card_range,
    X_pow_eq_monomial, cellExponent, monomial_mul_monomial, mul_one]

theorem newtonIdeal_zero (D : YoungDiagram) (a b : ℕ → R) :
    newtonIdeal D 0 a b = diagramIdeal R D := by
  unfold newtonIdeal diagramIdeal planeMonomialIdeal
  congr 1
  ext p
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨cellExponent c, by simpa using hc, (newton_zero a b c).symm⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨(e 1, e 0), he, by rw [newton_zero, cellExponent_roundTrip]⟩

variable {S : Type*} [CommRing S]

theorem map_newton (f : R →+* S) (u : R) (a b : ℕ → R) (c : ℕ × ℕ) :
    MvPolynomial.map f (newton u a b c) = newton (f u) (f ∘ a) (f ∘ b) c := by
  simp only [newton, map_mul, map_prod, map_sub, map_X, map_C, Function.comp_apply]

/-- The Newton ideals commute with arbitrary change of coefficients. -/
theorem map_newtonIdeal (f : R →+* S) (D : YoungDiagram) (u : R) (a b : ℕ → R) :
    (newtonIdeal D u a b).map (MvPolynomial.map f) =
      newtonIdeal D (f u) (f ∘ a) (f ∘ b) := by
  rw [newtonIdeal, Ideal.map_span, Set.image_image, newtonIdeal]
  congr 1
  ext p
  simp only [Set.mem_image, map_newton]

end QtSelection.Geometry.MonomialChart.Distraction
