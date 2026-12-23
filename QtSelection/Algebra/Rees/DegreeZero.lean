import QtSelection.Algebra.Rees.Grading

/-!
# The base ring as the degree-zero piece of a Rees algebra
-/

noncomputable section

namespace QtSelection.Algebra.Rees

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- The coefficient of a homogeneous element of degree zero, as a ring equivalence. -/
def degreeZeroRingEquiv : grading I 0 ≃+* R where
  toFun f := f.val.val.coeff 0
  invFun r := ⟨monomial I 0 r (by simp), monomial_mem_grading I 0 r _⟩
  left_inv f := Subtype.ext (monomial_coeff_eq_of_mem_grading I f.property)
  right_inv r := Polynomial.coeff_monomial_same 0 r
  map_add' f g := Polynomial.coeff_add f.val.val g.val.val 0
  map_mul' f g := Polynomial.mul_coeff_zero f.val.val g.val.val

@[simp]
theorem degreeZeroRingEquiv_apply (f : grading I 0) :
    degreeZeroRingEquiv I f = f.val.val.coeff 0 := rfl

@[simp]
theorem degreeZeroRingEquiv_symm_val (r : R) :
    ((degreeZeroRingEquiv I).symm r).val = monomial I 0 r (by simp) := rfl

end QtSelection.Algebra.Rees
