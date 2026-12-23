module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The total-degree grading in the additive-submonoid presentation
-/

public section

noncomputable section

open DirectSum MvPolynomial

namespace QtSelection.Algebra

variable (R ι : Type*) [CommRing R]

/-- The total-degree pieces of the polynomial algebra, as additive submonoids. -/
@[expose]
def polynomialHomogeneousGrade (d : ℕ) : AddSubmonoid (MvPolynomial ι R) :=
  (homogeneousSubmodule ι R d).toAddSubmonoid

instance polynomialHomogeneousGrade_decomposition :
    Decomposition (polynomialHomogeneousGrade R ι) where
  decompose' := (MvPolynomial.decomposition (σ := ι) (R := R)).decompose'
  left_inv := (MvPolynomial.decomposition (σ := ι) (R := R)).left_inv
  right_inv := (MvPolynomial.decomposition (σ := ι) (R := R)).right_inv

instance polynomialHomogeneousGrade_gradedMonoid :
    SetLike.GradedMonoid (polynomialHomogeneousGrade R ι) where
  one_mem := (MvPolynomial.HomogeneousSubmodule.gradedMonoid (σ := ι) (R := R)).one_mem
  mul_mem := (MvPolynomial.HomogeneousSubmodule.gradedMonoid (σ := ι) (R := R)).mul_mem

/-- Degree-zero projection of a polynomial is its constant term. -/
theorem polynomialHomogeneousGrade_decompose_zero (p : MvPolynomial ι R) :
    (decompose (polynomialHomogeneousGrade R ι) p 0 : MvPolynomial ι R) =
      C (constantCoeff p) := by
  rw [show (decompose (polynomialHomogeneousGrade R ι) p 0 : MvPolynomial ι R) =
    homogeneousComponent 0 p from MvPolynomial.decomposition.decompose'_apply p 0,
    homogeneousComponent_zero, constantCoeff_eq]

/-- A polynomial with unit constant term has a unit in its degree-zero piece. -/
theorem polynomialHomogeneousGrade_decompose_zero_isUnit {p : MvPolynomial ι R}
    (h : IsUnit (constantCoeff p)) :
    IsUnit (decompose (polynomialHomogeneousGrade R ι) p 0 : MvPolynomial ι R) := by
  rw [polynomialHomogeneousGrade_decompose_zero]
  exact h.map MvPolynomial.C

end QtSelection.Algebra
