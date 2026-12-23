module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.Algebra.Polynomial.Roots

/-!
# The characteristic form of two coordinate operators

The characteristic polynomial of a universal linear combination of the
coordinate operators retains the paired coordinates and their multiplicities.
It commutes with scalar extension and is multiplicative for disjoint blocks.
-/

@[expose] public section

namespace QtSelection.Geometry.CycleForm

open MvPolynomial

noncomputable section

variable {ι κ R S : Type*} [CommRing R] [CommRing S]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Two coordinate matrices, combined with independent linear coefficients. -/
def pencil (x y : Matrix ι ι R) : Matrix ι ι (MvPolynomial Bool R) :=
  Matrix.of fun i j ↦ X false * C (x i j) + X true * C (y i j)

/-- The cycle form `det(Z - U x - V y)`. -/
def form (x y : Matrix ι ι R) : Polynomial (MvPolynomial Bool R) :=
  (pencil x y).charpoly

/-- The characteristic form is preserved by an arbitrary change of base. -/
theorem form_map (f : R →+* S) (x y : Matrix ι ι R) :
    form (x.map f) (y.map f) = (form x y).map (MvPolynomial.map f) := by
  rw [form, form, ← Matrix.charpoly_map]
  congr 1
  apply Matrix.ext
  intro i j
  simp [pencil]

/-- The form of block-diagonal coordinate operators is the product of the
forms of the two summands. -/
theorem form_fromBlocks (x y : Matrix ι ι R) (x' y' : Matrix κ κ R) :
    form (Matrix.fromBlocks x 0 0 x') (Matrix.fromBlocks y 0 0 y') =
      form x y * form x' y' := by
  rw [form, form, form, show pencil (Matrix.fromBlocks x 0 0 x')
      (Matrix.fromBlocks y 0 0 y') = Matrix.fromBlocks (pencil x y) 0 0 (pencil x' y') from ?_]
  · exact Matrix.charpoly_fromBlocks_zero₂₁ (pencil x y) 0 (pencil x' y')
  · apply Matrix.ext
    intro i j
    cases i <;> cases j <;> simp [pencil, Matrix.fromBlocks]

/-- An ordered tuple of reduced points has the product of the corresponding
linear forms. This expression is symmetric in the labels. -/
theorem form_diagonal (x y : ι → R) :
    form (Matrix.diagonal x) (Matrix.diagonal y) =
      ∏ i, (Polynomial.X - Polynomial.C (X false * C (x i) + X true * C (y i))) := by
  rw [form, show pencil (Matrix.diagonal x) (Matrix.diagonal y) =
      Matrix.diagonal (fun i ↦ X false * C (x i) + X true * C (y i)) from ?_,
    Matrix.charpoly_diagonal]
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp [pencil]
  · simp [pencil, Matrix.diagonal_apply_ne _ h]

/-- The linear form corresponding to the two coordinates of a point. -/
def linearForm (p : R × R) : MvPolynomial Bool R :=
  X false * C p.1 + X true * C p.2

theorem linearForm_injective : Function.Injective (linearForm (R := R)) := by
  intro p q h
  apply Prod.ext
  · have hAt := congrArg (eval (fun b : Bool ↦ if b then (0 : R) else 1)) h
    simpa [linearForm] using hAt
  · have hAt := congrArg (eval (fun b : Bool ↦ if b then (1 : R) else 0)) h
    simpa [linearForm] using hAt

/-- The form of an effective cycle, with a factor for each occurrence of a point. -/
def cyclePolynomial (D : Multiset (R × R)) : Polynomial (MvPolynomial Bool R) :=
  (D.map fun p ↦ Polynomial.X - Polynomial.C (linearForm p)).prod

/-- The characteristic form determines the entire multiset of coordinate
pairs, including their multiplicities. -/
theorem cyclePolynomial_injective [IsDomain R] : Function.Injective (cyclePolynomial (R := R)) := by
  classical
  intro D E h
  have hRoots (s : Multiset (R × R)) : (cyclePolynomial s).roots = s.map linearForm := by
    simpa only [cyclePolynomial, Multiset.map_map, Function.comp_def] using
      Polynomial.roots_multiset_prod_X_sub_C (s.map linearForm)
  exact Multiset.map_injective linearForm_injective
    ((hRoots D).symm.trans ((congrArg Polynomial.roots h).trans (hRoots E)))

/-- A diagonal tuple has the form of its effective cycle with its labels forgotten. -/
theorem form_diagonal_eq_cyclePolynomial (x y : ι → R) :
    form (Matrix.diagonal x) (Matrix.diagonal y) =
      cyclePolynomial (Finset.univ.val.map (fun i ↦ (x i, y i))) := by
  rw [form_diagonal, cyclePolynomial, Multiset.map_map]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem pencil_eq_smul_map (x y : Matrix ι ι R) :
    pencil x y = (X false : MvPolynomial Bool R) • x.map C +
      (X true : MvPolynomial Bool R) • y.map C := by
  rfl

private theorem pencil_isNilpotent (x y : Matrix ι ι R) (hxy : Commute x y)
    (hx : IsNilpotent x) (hy : IsNilpotent y) : IsNilpotent (pencil x y) := by
  rw [pencil_eq_smul_map]
  let f : Matrix ι ι R →+* Matrix ι ι (MvPolynomial Bool R) :=
    (C : R →+* MvPolynomial Bool R).mapMatrix
  apply ((hxy.map f).smul_left (X false : MvPolynomial Bool R)).smul_right
    (X true : MvPolynomial Bool R) |>.isNilpotent_add ((hx.map f).smul _) ((hy.map f).smul _)

/-- In a punctual block the nilpotent parts of the two coordinate
operators do not alter the multiplicity of its support point. -/
theorem form_punctual [IsDomain R] (p : R × R) (x y : Matrix ι ι R)
    (hxy : Commute x y) (hx : IsNilpotent x) (hy : IsNilpotent y) :
    form (x + Matrix.scalar ι p.1) (y + Matrix.scalar ι p.2) =
      (Polynomial.X - Polynomial.C (linearForm p)) ^ Fintype.card ι := by
  have hPencil : pencil (x + Matrix.scalar ι p.1) (y + Matrix.scalar ι p.2) =
      pencil x y - Matrix.scalar ι (-linearForm p) := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst j
      simp [pencil, linearForm, Matrix.scalar, mul_add]
      ring
    · simp [pencil, Matrix.scalar, Matrix.diagonal_apply_ne _ hij]
  have hNil := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent (pencil_isNilpotent x y hxy hx hy)
  have hChar := sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp hNil)
  rw [form, hPencil, Matrix.charpoly_sub_scalar, hChar, Polynomial.pow_comp,
    Polynomial.X_comp, map_neg, sub_eq_add_neg]

/-- Simultaneous change of coordinates preserves the entire characteristic form. -/
theorem form_conjugate (x y u v : Matrix ι ι R) (h : v * u = 1) :
    form (u * x * v) (u * y * v) = form x y := by
  let f : R →+* MvPolynomial Bool R := C
  have hPencil : pencil (u * x * v) (u * y * v) =
      u.map f * pencil x y * v.map f := by
    simp only [f, pencil_eq_smul_map, Matrix.map_mul, Matrix.mul_smul,
      Matrix.smul_mul, mul_add, add_mul]
  have hInv : v.map f * u.map f = 1 := by
    change f.mapMatrix v * f.mapMatrix u = 1
    rw [← map_mul, h, map_one]
  rw [form, form, hPencil, Matrix.charpoly_mul_comm, ← mul_assoc, hInv, one_mul]

variable {A : Type*} [CommRing A] [Algebra R A]

/-- The characteristic form of two coordinate functions on a finite free algebra. -/
def formOfAlgebra (B : Module.Basis ι R A) (x y : A) : Polynomial (MvPolynomial Bool R) :=
  form (Algebra.leftMulMatrix B x) (Algebra.leftMulMatrix B y)

/-- This form is independent of the chosen frame. -/
theorem formOfAlgebra_eq (B D : Module.Basis ι R A) (x y : A) :
    formOfAlgebra B x y = formOfAlgebra D x y := by
  let u := B.toMatrix D
  let v := D.toMatrix B
  have hMul (z : A) : u * Algebra.leftMulMatrix D z * v = Algebra.leftMulMatrix B z := by
    simp only [u, v, Algebra.leftMulMatrix_apply,
      basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  change form (Algebra.leftMulMatrix B x) (Algebra.leftMulMatrix B y) = _
  rw [← hMul x, ← hMul y, form_conjugate _ _ _ _ (D.toMatrix_mul_toMatrix_flip B)]
  rfl

end
end QtSelection.Geometry.CycleForm
