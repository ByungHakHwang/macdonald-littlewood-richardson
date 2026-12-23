import QtSelection.LR.Horn.Spectra.RightMatrixPolynomialAction

/-!
# Polynomial coefficients of matrix monoid representations

A representation whose coefficients are homogeneous polynomials has
equivariant coefficient maps into the homogeneous polynomial module
with its right translation action.
-/

noncomputable section

open scoped Matrix MonoidAlgebra

namespace QtSelection.LR.Horn

variable {m V : Type*} [Fintype m] [DecidableEq m] [AddCommGroup V] [Module ℂ V]

private abbrev Poly (m : Type*) := MvPolynomial (m × m) ℂ
private abbrev Mat (m : Type*) := Matrix m m ℂ

/-- All matrix coefficients of an action are polynomial functions of
one fixed total degree. -/
def HasHomogeneousMatrixCoefficients (ρ : Representation ℂ (Mat m) V) (d : ℕ) : Prop :=
  ∀ (f : Module.Dual ℂ V) (v : V), ∃ p : Poly m, p.IsHomogeneous d ∧
    ∀ A : Mat m, matrixPolynomialEval A p = f (ρ A v)

/-- The polynomial coefficient attached to a linear functional and a vector. -/
def representationCoefficientPolynomial {ρ : Representation ℂ (Mat m) V} {d : ℕ}
    (h : HasHomogeneousMatrixCoefficients ρ d) (f : Module.Dual ℂ V) (v : V) : Poly m :=
  Classical.choose (h f v)

theorem representationCoefficientPolynomial_isHomogeneous {ρ : Representation ℂ (Mat m) V} {d : ℕ}
    (h : HasHomogeneousMatrixCoefficients ρ d) (f : Module.Dual ℂ V) (v : V) :
    (representationCoefficientPolynomial h f v).IsHomogeneous d := (Classical.choose_spec (h f v)).1

theorem matrixPolynomialEval_representationCoefficientPolynomial {ρ : Representation ℂ (Mat m) V} {d : ℕ}
    (h : HasHomogeneousMatrixCoefficients ρ d) (f : Module.Dual ℂ V) (v : V) (A : Mat m) :
    matrixPolynomialEval A (representationCoefficientPolynomial h f v) = f (ρ A v) :=
  (Classical.choose_spec (h f v)).2 A

/-- Fixing the linear functional gives a linear coefficient map. -/
def representationCoefficientLinearMap {ρ : Representation ℂ (Mat m) V} {d : ℕ}
    (h : HasHomogeneousMatrixCoefficients ρ d) (f : Module.Dual ℂ V) :
    V →ₗ[ℂ] MvPolynomial.homogeneousSubmodule (m × m) ℂ d where
  toFun v := ⟨representationCoefficientPolynomial h f v, representationCoefficientPolynomial_isHomogeneous h f v⟩
  map_add' v w := by
    apply Subtype.ext
    apply matrixPolynomial_ext
    intro A
    change matrixPolynomialEval A (representationCoefficientPolynomial h f (v+w)) =
      matrixPolynomialEval A (representationCoefficientPolynomial h f v + representationCoefficientPolynomial h f w)
    simp only [map_add, matrixPolynomialEval_representationCoefficientPolynomial]
  map_smul' c v := by
    apply Subtype.ext
    apply matrixPolynomial_ext
    intro A
    change matrixPolynomialEval A (representationCoefficientPolynomial h f (c • v)) =
      matrixPolynomialEval A (c • representationCoefficientPolynomial h f v)
    simp only [matrixPolynomialEval_representationCoefficientPolynomial, map_smul, MvPolynomial.smul_eval, smul_eq_mul]

/-- The fixed-functional coefficient map intertwines the original
action and the right translation on polynomials. -/
theorem representationCoefficientLinearMap_intertwines {ρ : Representation ℂ (Mat m) V} {d : ℕ}
    (h : HasHomogeneousMatrixCoefficients ρ d) (f : Module.Dual ℂ V) (B : Mat m) (v : V) :
    representationCoefficientLinearMap h f (ρ B v) =
      rightHomogeneousMatrixPolynomialRepresentation d B (representationCoefficientLinearMap h f v) := by
  apply Subtype.ext
  apply matrixPolynomial_ext
  intro A
  change matrixPolynomialEval A (representationCoefficientPolynomial h f (ρ B v)) =
    matrixPolynomialEval A (rightMatrixPolynomial B (representationCoefficientPolynomial h f v))
  simp only [matrixPolynomialEval_rightMatrixPolynomial, matrixPolynomialEval_representationCoefficientPolynomial,
    map_mul, Module.End.mul_apply]

end QtSelection.LR.Horn
