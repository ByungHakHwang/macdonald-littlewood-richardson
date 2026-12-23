import QtSelection.Geometry.Character.PolynomialEvaluationKoszulAction

/-!
# Weighted permutations on the polynomial evaluation Koszul resolution
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Koszul

open MvPolynomial

universe u

set_option quotPrecheck false

variable (K B : Type u) [CommRing K] [CommRing B] [Algebra K B] {n : ℕ}

local notation "P" => MvPolynomial (Fin n) K
local notation "D" => P ⊗[K] B

variable (b : Fin n → B)

private abbrev polynomialShiftLabel (_ : Type u) (r : ℕ) := KoszulFin.{u} r
local notation "L" => polynomialShiftLabel K n
local notation "a" => polynomialShiftEquations K B b

variable (σ : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K) (ψ : B ≃ₐ[K] B)
variable (π : Equiv.Perm (Fin n)) (w : Fin n → K)

local notation "τ" => (Algebra.TensorProduct.congr σ ψ).toRingEquiv
local notation "hτ" => polynomialShiftCongr_comp_algebraMap K B σ ψ

private def polynomialShiftPermutation {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (KoszulFin.{u} n) :=
  ((Equiv.ulift : KoszulFin.{u} n ≃ Fin n).symm.permCongr π)

/-- The lifted weighted permutation sends the basis vector of equation
(i) to its new equation vector with coefficient (w_i). -/
def polynomialShiftWeightedCoordinateMap : (L → D) →ₗ[D] (L → D) :=
  Matrix.toLin (Pi.basisFun D L) (Pi.basisFun D L)
    (equationWeightedPermutationMatrix (polynomialShiftPermutation π) (fun i ↦ algebraMap K D (w i.down)))

variable (hσ : ∀ i, σ (X i) = C (w i) * X (π i))
variable (hEval : ∀ p : MvPolynomial (Fin n) K, aeval b (σ p) = ψ (aeval b p))

include hσ hEval in
private theorem polynomialShiftEquation_weightedPermutation (i : L) :
    τ (finEquations a i) =
      algebraMap K D (w i.down) • finEquations a (polynomialShiftPermutation π i) :=
  polynomialShiftCongr_equations K B b σ ψ π w hσ hEval i.down

include hσ hEval in
/-- The shifted equation ideal is preserved by the simultaneous automorphism
of the two tensor factors that define its coefficients. -/
theorem polynomialShiftWeightedIdeal_le :
    Ideal.span (Set.range (finEquations (τ ∘ a))) ≤ Ideal.span (Set.range (finEquations a)) :=
  ideal_le_of_equations_weightedPermutation τ a (polynomialShiftPermutation π)
    (fun i ↦ algebraMap K D (w i.down))
    (polynomialShiftEquation_weightedPermutation K B b σ ψ π w hσ hEval)

include hσ hEval in
/-- The weighted coordinate matrix implements the given automorphism in the
Koszul differential. -/
theorem polynomialShiftWeightedCoordinateMap_covector :
    (coordinateCovector (finEquations a)).comp (polynomialShiftWeightedCoordinateMap K B π w) =
      coordinateCovector (finEquations (τ ∘ a)) := by
  apply (Pi.basisFun D L).ext
  intro i
  rw [LinearMap.comp_apply, polynomialShiftWeightedCoordinateMap, equationWeightedPermutationMatrix_apply_basis,
    map_smul, coordinateCovector_apply_basis, coordinateCovector_apply_basis]
  exact (polynomialShiftEquation_weightedPermutation K B b σ ψ π w hσ hEval i).symm

variable [Module.Projective K B]

/-- The simultaneous weighted permutation lifts the native action on the
evaluation module to its polynomial projective resolution. -/
theorem polynomialEvaluationWeightedKoszulAutomorphism_augmentation :
    let Q := polynomialEvaluationProjectiveResolution K B b
    let v := polynomialEvaluationAutomorphism K B b σ ψ hEval
    let φ := scalarComplexAutomorphism σ.toRingEquiv τ hτ a (polynomialShiftWeightedCoordinateMap K B π w)
      (polynomialShiftWeightedCoordinateMap_covector K B b σ ψ π w hσ hEval)
    φ.f 0 ≫ (ModuleCat.restrictScalars σ.toRingHom).map (Q.π.f 0) = Q.π.f 0 ≫ v :=
  polynomialEvaluationKoszulAutomorphism_augmentation K B b σ ψ hEval
    (polynomialShiftWeightedIdeal_le K B b σ ψ π w hσ hEval)
    (polynomialShiftWeightedCoordinateMap K B π w)
    (polynomialShiftWeightedCoordinateMap_covector K B b σ ψ π w hσ hEval)

end QtSelection.Geometry.Koszul
