import QtSelection.Geometry.HamiltonianFlow.YFixedRowIdeal

/-!
# Regular observables for Ferrers row coefficients
-/

noncomputable section

namespace QtSelection.Geometry.HamiltonianFlow

open MonomialChart MonomialChart.Atlas MonomialChart.Representable
open scoped Matrix Polynomial

variable {n : ℕ} (D : FerrersIndex n)

local notation "W" => ferrersWords D
local notation "A" => CoordinateRing ℂ W
local notation "μ" => D.down.val

/-- One orbit coordinate of a word in the universal Ferrers chart. -/
def ferrersWordObservable (a b : ℕ) (j : ULift (Fin n)) : A :=
  (pointOfHom (AlgHom.id ℂ A)).toOperators.orbit (word (a, b)) j

private theorem wordOrbit_eq_mulVec {K : Type*} [CommRing K] (P : MatrixPoint K W)
    (a b : ℕ) (j : ULift (Fin n)) :
    P.toOperators.orbit (word (a, b)) j = (((P.x ^ a * P.y ^ b) *ᵥ P.vector) j) := by
  rw [Operators.orbit_apply, Operators.evaluate_word]
  change ((Matrix.toLinAlgEquiv' P.x ^ a * Matrix.toLinAlgEquiv' P.y ^ b) P.vector) j = _
  rw [← map_pow, ← map_pow, ← map_mul, Matrix.toLinAlgEquiv'_apply]

/-- Universal orbit coordinates specialize to the actual word coordinates. -/
theorem eval_ferrersWordObservable {K : Type*} [CommRing K] [Algebra ℂ K]
    (e : A →ₐ[ℂ] K) (a b : ℕ) (j : ULift (Fin n)) :
    e (ferrersWordObservable D a b j) = (pointOfHom e).toOperators.orbit (word (a, b)) j := by
  let P := pointOfHom (AlgHom.id ℂ A)
  have hP : pointOfHom e = P.map e.toRingHom := by
    rw [← AlgHom.comp_id e, pointOfHom_comp]
    rfl
  rw [ferrersWordObservable, wordOrbit_eq_mulVec, hP, wordOrbit_eq_mulVec]
  change e.toRingHom (((P.x ^ a * P.y ^ b) *ᵥ P.vector) j) = _
  rw [e.toRingHom.map_mulVec]
  change (e.toRingHom.mapMatrix (P.x ^ a * P.y ^ b) *ᵥ (e ∘ P.vector)) j = _
  rw [map_mul, map_pow, map_pow]
  rfl

/-- The nonleading coefficient of a Ferrers row is a regular function on
the ambient affine chart. -/
def ferrersRowCoeffObservable (i a : ℕ) : A :=
  -∑ j ∈ Finset.univ.filter (fun j ↦ (W j).2 = i ∧ (W j).1 = a),
    ferrersWordObservable D ((μ).rowLen i) i j

/-- The coefficient observable evaluates by reading the row of the word
orbit over any coefficient algebra, including the dual numbers. -/
theorem eval_ferrersRowCoeffObservable_eq_orbit {K : Type*} [CommRing K] [Algebra ℂ K]
    (e : A →ₐ[ℂ] K) (i a : ℕ) :
    e (ferrersRowCoeffObservable D i a) =
      -∑ j ∈ Finset.univ.filter (fun j ↦ (W j).2 = i ∧ (W j).1 = a),
        (pointOfHom e).toOperators.orbit (word ((μ).rowLen i, i)) j := by
  simp only [ferrersRowCoeffObservable, map_neg, map_sum, eval_ferrersWordObservable]

/-- Evaluation of the regular observable gives the actual row coefficient. -/
theorem eval_ferrersRowCoeffObservable (e : A →ₐ[ℂ] ℂ) (i a : ℕ) (ha : a < (μ).rowLen i) :
    e (ferrersRowCoeffObservable D i a) = (ferrersRowPolynomial D (pointOfHom e) i).coeff a := by
  classical
  simp only [ferrersRowCoeffObservable, map_neg, map_sum, eval_ferrersWordObservable,
    ferrersRowPolynomial, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  rw [ite_eq_right (ne_of_lt ha), zero_sub]
  congr 1
  rw [← Finset.filter_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : (W j).1 = a
  · simp [h]
  · simp [h, Ne.symm h]

end QtSelection.Geometry.HamiltonianFlow
