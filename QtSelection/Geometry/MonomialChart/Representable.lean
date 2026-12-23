import QtSelection.Geometry.MonomialChart

/-!
# Coordinate ring of a monomial-basis chart

The polynomial coordinates are the entries of the two coordinate multiplication
matrices and the cyclic vector. Impose that the matrices commute and that every
prescribed monomial applied to the cyclic vector gives the corresponding standard
basis vector.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Representable

open MvPolynomial
open scoped Matrix

/-- The entries of the two matrices and the cyclic vector. -/
inductive Variable (ι : Type*)
  | x : ι → ι → Variable ι
  | y : ι → ι → Variable ι
  | vector : ι → Variable ι

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {S R T : Type*} [CommRing S] [CommRing R] [CommRing T]

abbrev Polynomials (S ι : Type*) [CommRing S] := MvPolynomial (Variable ι) S

/-- The matrix of the first coordinate entries. -/
def genericX (S ι : Type*) [CommRing S] : Matrix ι ι (Polynomials S ι) :=
  fun i j => X (.x i j)

/-- The matrix of the second coordinate entries. -/
def genericY (S ι : Type*) [CommRing S] : Matrix ι ι (Polynomials S ι) :=
  fun i j => X (.y i j)

/-- The generic cyclic vector. -/
def genericVector (S ι : Type*) [CommRing S] : ι → Polynomials S ι :=
  fun i => X (.vector i)

/-- A matrix entry of the commutator. -/
def commutationEquation (S : Type*) [CommRing S] (i j : ι) : Polynomials S ι :=
  (genericX S ι * genericY S ι) i j - (genericY S ι * genericX S ι) i j

/-- A coordinate of the relation prescribing the image of a basis monomial. -/
def basisEquation (S : Type*) [CommRing S] (exponents : ι → ℕ × ℕ)
    (i j : ι) : Polynomials S ι :=
  (((genericX S ι) ^ (exponents j).1 * (genericY S ι) ^ (exponents j).2) *ᵥ
    genericVector S ι) i - (Pi.single j 1 : ι → Polynomials S ι) i

/-- The equations for commuting operator data with the specified monomial words. -/
def equationIdeal (S : Type*) [CommRing S] (exponents : ι → ℕ × ℕ) :
    Ideal (Polynomials S ι) :=
  Ideal.span (Set.range (fun p : ι × ι => commutationEquation S p.1 p.2) ∪
    Set.range (fun p : ι × ι => basisEquation S exponents p.1 p.2))

/-- The coordinate ring of the affine chart. -/
abbrev CoordinateRing (S : Type*) [CommRing S] (exponents : ι → ℕ × ℕ) :=
  Polynomials S ι ⧸ equationIdeal S exponents

theorem commutation_mem (exponents : ι → ℕ × ℕ) (i j : ι) :
    commutationEquation S i j ∈ equationIdeal S exponents :=
  Ideal.subset_span (Or.inl ⟨(i, j), rfl⟩)

theorem basis_mem (exponents : ι → ℕ × ℕ) (i j : ι) :
    basisEquation S exponents i j ∈ equationIdeal S exponents :=
  Ideal.subset_span (Or.inr ⟨(i, j), rfl⟩)

private theorem map_word_vector (f : S →+* R) (x y : Matrix ι ι S) (v : ι → S)
    (a b : ℕ) (i : ι) :
    f (((x ^ a * y ^ b) *ᵥ v) i) =
      ((((x.map f) ^ a * (y.map f) ^ b) *ᵥ (f ∘ v)) i) := by
  rw [f.map_mulVec]
  change ((f.mapMatrix (x ^ a * y ^ b)) *ᵥ (f ∘ v)) i = _
  rw [map_mul, map_pow, map_pow]
  rfl

omit [Fintype ι] in
private theorem map_standard_basis (f : S →+* R) (i j : ι) :
    f ((Pi.single j 1 : ι → S) i) = (Pi.single j 1 : ι → R) i := by
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

/-- A chart point using the standard module basis indexed by the monomials. -/
structure MatrixPoint (R : Type*) [CommRing R] (exponents : ι → ℕ × ℕ) where
  x : Matrix ι ι R
  y : Matrix ι ι R
  vector : ι → R
  commute : Commute x y
  word_eq : ∀ j, (x ^ (exponents j).1 * y ^ (exponents j).2) *ᵥ vector = Pi.single j 1

namespace MatrixPoint

variable {exponents : ι → ℕ × ℕ} (P : MatrixPoint R exponents)

theorem ext_data {P Q : MatrixPoint R exponents} (hx : P.x = Q.x)
    (hy : P.y = Q.y) (hv : P.vector = Q.vector) : P = Q := by
  cases P
  cases Q
  cases hx
  cases hy
  cases hv
  rfl

/-- Apply a ring homomorphism to every matrix and vector entry. -/
def map (f : R →+* T) : MatrixPoint T exponents where
  x := P.x.map f
  y := P.y.map f
  vector := f ∘ P.vector
  commute := P.commute.map f.mapMatrix
  word_eq j := by
    funext i
    rw [← map_word_vector f, ← map_standard_basis f]
    exact congrArg f (congrFun (P.word_eq j) i)

/-- Matrices act on the coordinate space by multiplication with a column vector. -/
def toOperators : Operators (Pi.basisFun R ι) exponents where
  x := Matrix.toLinAlgEquiv' P.x
  y := Matrix.toLinAlgEquiv' P.y
  vector := P.vector
  commute := P.commute.map Matrix.toLinAlgEquiv'
  word_eq j := by
    rw [← map_pow, ← map_pow, ← map_mul, Matrix.toLinAlgEquiv'_apply, Pi.basisFun_apply]
    exact P.word_eq j

/-- Take the matrices of the operators in the standard basis. -/
def ofOperators (D : Operators (Pi.basisFun R ι) exponents) : MatrixPoint R exponents where
  x := LinearMap.toMatrixAlgEquiv' D.x
  y := LinearMap.toMatrixAlgEquiv' D.y
  vector := D.vector
  commute := D.commute.map LinearMap.toMatrixAlgEquiv'
  word_eq j := by
    rw [← Matrix.toLinAlgEquiv'_apply, map_mul, map_pow, map_pow,
      Matrix.toLinAlgEquiv'_toMatrixAlgEquiv', Matrix.toLinAlgEquiv'_toMatrixAlgEquiv',
      ← Pi.basisFun_apply]
    exact D.word_eq j

/-- The matrix description and the linear-operator description of a chart point agree. -/
def equivOperators : MatrixPoint R exponents ≃ Operators (Pi.basisFun R ι) exponents where
  toFun := toOperators
  invFun := ofOperators
  left_inv P := by
    apply ext_data
    · exact LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' P.x
    · exact LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' P.y
    · rfl
  right_inv D := by
    apply Operators.ext_data
    · exact Matrix.toLinAlgEquiv'_toMatrixAlgEquiv' D.x
    · exact Matrix.toLinAlgEquiv'_toMatrixAlgEquiv' D.y
    · rfl

end MatrixPoint

section Evaluation

variable [Algebra S R]

omit [DecidableEq ι] in
private theorem eval_commutation (f : Polynomials S ι →ₐ[S] R) (i j : ι) :
    f (commutationEquation S i j) =
      ((genericX S ι).map f * (genericY S ι).map f) i j -
        ((genericY S ι).map f * (genericX S ι).map f) i j := by
  rw [commutationEquation, map_sub]
  exact congrArg₂ (· - ·) (f.toRingHom.map_matrix_mul _ _ i j)
    (f.toRingHom.map_matrix_mul _ _ i j)

private theorem eval_basis (f : Polynomials S ι →ₐ[S] R)
    (exponents : ι → ℕ × ℕ) (i j : ι) :
    f (basisEquation S exponents i j) =
      ((((genericX S ι).map f) ^ (exponents j).1 *
        ((genericY S ι).map f) ^ (exponents j).2) *ᵥ (f ∘ genericVector S ι)) i -
      (Pi.single j 1 : ι → R) i := by
  rw [basisEquation, map_sub]
  exact congrArg₂ (· - ·) (map_word_vector f.toRingHom _ _ _ _ _ _)
    (map_standard_basis f.toRingHom _ _)

variable {exponents : ι → ℕ × ℕ}

/-- The assignments of the variables obtained from a matrix chart point. -/
def assignment (P : MatrixPoint R exponents) : Variable ι → R
  | .x i j => P.x i j
  | .y i j => P.y i j
  | .vector i => P.vector i

/-- The polynomial evaluation map associated to a chart point. -/
def evaluateAt (P : MatrixPoint R exponents) : Polynomials S ι →ₐ[S] R :=
  aeval (assignment P)

private theorem evaluateAt_x (P : MatrixPoint R exponents) :
    (genericX S ι).map (evaluateAt P) = P.x := by
  ext i j
  simp [genericX, evaluateAt, assignment]

private theorem evaluateAt_y (P : MatrixPoint R exponents) :
    (genericY S ι).map (evaluateAt P) = P.y := by
  ext i j
  simp [genericY, evaluateAt, assignment]

private theorem evaluateAt_vector (P : MatrixPoint R exponents) :
    evaluateAt (S := S) P ∘ genericVector S ι = P.vector := by
  funext i
  simp [genericVector, evaluateAt, assignment]

/-- Evaluation at a chart point factors through the chart coordinate ring. -/
def homOfPoint (P : MatrixPoint R exponents) : CoordinateRing S exponents →ₐ[S] R :=
  Ideal.Quotient.liftₐ (equationIdeal S exponents) (evaluateAt P) <| by
    intro f hf
    have hker : equationIdeal S exponents ≤ RingHom.ker (evaluateAt (S := S) P).toRingHom := by
      rw [equationIdeal, Ideal.span_le]
      rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
      · apply RingHom.mem_ker.mpr
        change evaluateAt P (commutationEquation S i j) = 0
        rw [eval_commutation, evaluateAt_x, evaluateAt_y, P.commute.eq, sub_self]
      · apply RingHom.mem_ker.mpr
        change evaluateAt P (basisEquation S exponents i j) = 0
        rw [eval_basis, evaluateAt_x, evaluateAt_y, evaluateAt_vector, P.word_eq, sub_self]
    exact hker hf

@[simp] theorem homOfPoint_mk (P : MatrixPoint R exponents) (p : Polynomials S ι) :
    homOfPoint P (Ideal.Quotient.mk (equationIdeal S exponents) p) = evaluateAt P p :=
  rfl

/-- View a chart point as a homomorphism from the ambient polynomial ring. -/
def pullback (f : CoordinateRing S exponents →ₐ[S] R) : Polynomials S ι →ₐ[S] R :=
  f.comp (Ideal.Quotient.mkₐ S (equationIdeal S exponents))

private theorem pullback_commutation_zero (f : CoordinateRing S exponents →ₐ[S] R)
    (i j : ι) : pullback f (commutationEquation S i j) = 0 := by
  change f (Ideal.Quotient.mk (equationIdeal S exponents) (commutationEquation S i j)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (commutation_mem exponents i j), map_zero]

private theorem pullback_basis_zero (f : CoordinateRing S exponents →ₐ[S] R)
    (i j : ι) : pullback f (basisEquation S exponents i j) = 0 := by
  change f (Ideal.Quotient.mk (equationIdeal S exponents) (basisEquation S exponents i j)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (basis_mem exponents i j), map_zero]

/-- A chart homomorphism determines its coordinate matrices and cyclic vector. -/
def pointOfHom (f : CoordinateRing S exponents →ₐ[S] R) : MatrixPoint R exponents where
  x := (genericX S ι).map (pullback f)
  y := (genericY S ι).map (pullback f)
  vector := pullback f ∘ genericVector S ι
  commute := by
    apply Matrix.ext
    intro i j
    exact sub_eq_zero.mp ((eval_commutation (pullback f) i j).symm.trans
      (pullback_commutation_zero f i j))
  word_eq j := by
    funext i
    exact sub_eq_zero.mp ((eval_basis (pullback f) exponents i j).symm.trans
      (pullback_basis_zero f i j))

theorem pointOfHom_homOfPoint (P : MatrixPoint R exponents) :
    pointOfHom (homOfPoint (S := S) P) = P := by
  apply MatrixPoint.ext_data
  · exact evaluateAt_x P
  · exact evaluateAt_y P
  · exact evaluateAt_vector P

theorem homOfPoint_pointOfHom (f : CoordinateRing S exponents →ₐ[S] R) :
    homOfPoint (pointOfHom f) = f := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro v
  change evaluateAt (pointOfHom f) (X v) = pullback f (X v)
  rw [evaluateAt, aeval_X]
  cases v <;> rfl

/-- The chart ring represents the functor of matrix points. -/
def homEquivMatrixPoint : (CoordinateRing S exponents →ₐ[S] R) ≃ MatrixPoint R exponents where
  toFun := pointOfHom
  invFun := homOfPoint
  left_inv := homOfPoint_pointOfHom
  right_inv := pointOfHom_homOfPoint

/-- The chart ring represents the operator data over every base algebra. -/
def homEquivOperators :
    (CoordinateRing S exponents →ₐ[S] R) ≃ Operators (Pi.basisFun R ι) exponents :=
  homEquivMatrixPoint.trans MatrixPoint.equivOperators

/-- The chart ring points classify plane ideals with the specified quotient basis. -/
def homEquivChartIdeal : (CoordinateRing S exponents →ₐ[S] R) ≃ ChartIdeal R exponents :=
  homEquivOperators.trans (Operators.equivChartIdeal (Pi.basisFun R ι) exponents)

variable [Algebra S T]

theorem pointOfHom_comp (g : R →ₐ[S] T) (f : CoordinateRing S exponents →ₐ[S] R) :
    pointOfHom (g.comp f) = (pointOfHom f).map g.toRingHom := by
  apply MatrixPoint.ext_data <;> rfl

end Evaluation

/-- A matrix reducing to the identity over a square-zero quotient is invertible. -/
theorem isUnit_of_squareZero_mapMatrix_eq_one {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (hSq : ∀ a b : A, f a = 0 → f b = 0 → a * b = 0)
    (U : Matrix ι ι A) (hU : f.mapMatrix U = 1) : IsUnit U := by
  let C := U - 1
  have hC : f.mapMatrix C = 0 := by
    change f.mapMatrix (U - 1) = 0
    rw [map_sub, hU, map_one, sub_self]
  have hNil : IsNilpotent C := by
    refine ⟨2, ?_⟩
    rw [pow_two]
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ ↦
      hSq _ _ (congrFun (congrFun hC i) k) (congrFun (congrFun hC k) j)
  simpa [C] using hNil.isUnit_add_one

end QtSelection.Geometry.MonomialChart.Representable
