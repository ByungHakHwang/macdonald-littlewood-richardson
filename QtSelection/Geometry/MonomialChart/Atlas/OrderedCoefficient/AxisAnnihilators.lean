import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient

/-!
# Monic coordinate equations for an ordered cycle

Specializing a compatible cycle to either coordinate axis gives the
characteristic polynomial of that coordinate. Cayley–Hamilton turns each
into an equation on the original finite quotient.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The product of the projected linear factors of an ordered list. -/
def orderedAxisPolynomial (p : OrderedLabel.{u} n → R × R) (b : Bool) : Polynomial R :=
  ∏ i, (Polynomial.X - Polynomial.C (if b then (p i).2 else (p i).1))

/-- Each coordinate polynomial is monic, with repeated coordinates retained. -/
theorem orderedAxisPolynomial_monic (p : OrderedLabel.{u} n → R × R) (b : Bool) :
    (orderedAxisPolynomial p b).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)

/-- These monic equations commute with changing the coefficients. -/
theorem orderedAxisPolynomial_map {K : Type u} [CommRing K] (f : R →+* K)
    (p : OrderedLabel.{u} n → R × R) (b : Bool) :
    (orderedAxisPolynomial p b).map f = orderedAxisPolynomial (fun i ↦ (f (p i).1, f (p i).2)) b := by
  cases b <;> simp [orderedAxisPolynomial, Polynomial.map_prod]

private def axisEvaluation (R : Type*) [CommRing R] (b : Bool) : MvPolynomial Bool R →+* R :=
  MvPolynomial.eval fun c ↦ if c = b then 1 else 0

private theorem form_map_axisEvaluation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : Matrix ι ι R) (b : Bool) :
    (CycleForm.form x y).map (axisEvaluation R b) = (if b then y else x).charpoly := by
  rw [CycleForm.form, ← Matrix.charpoly_map]
  congr 1
  ext i j
  cases b <;> simp [CycleForm.pencil, axisEvaluation]

private theorem orderedPointForm_map_axisEvaluation (p : OrderedLabel.{u} n → R × R) (b : Bool) :
    (orderedPointForm p).map (axisEvaluation R b) = orderedAxisPolynomial p b := by
  rw [orderedPointForm_eq_diagonal, form_map_axisEvaluation]
  cases b <;> simp [orderedAxisPolynomial, Matrix.charpoly_diagonal]

/-- When the ordered list realizes the pencil of a finite algebra, its two
coordinate polynomials annihilate the corresponding elements. -/
theorem orderedAxisPolynomial_aeval_eq_zero_of_formOfAlgebra_eq
    {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra R A]
    (B : Module.Basis ι R A) (x y : A) (p : OrderedLabel.{u} n → R × R)
    (h : CycleForm.formOfAlgebra B x y = orderedPointForm p) (b : Bool) :
    Polynomial.aeval (if b then y else x) (orderedAxisPolynomial p b) = 0 := by
  have he := congrArg (fun f : Polynomial (MvPolynomial Bool R) ↦ f.map (axisEvaluation R b)) h
  change (CycleForm.form (Algebra.leftMulMatrix B x) (Algebra.leftMulMatrix B y)).map
      (axisEvaluation R b) = (orderedPointForm p).map (axisEvaluation R b) at he
  rw [form_map_axisEvaluation, orderedPointForm_map_axisEvaluation] at he
  cases b
  · exact he ▸ Algebra.aeval_charpoly_leftMulMatrix B x
  · exact he ▸ Algebra.aeval_charpoly_leftMulMatrix B y

end QtSelection.Geometry.MonomialChart.Atlas
