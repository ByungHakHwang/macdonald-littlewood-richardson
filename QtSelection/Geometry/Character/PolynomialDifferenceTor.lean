import QtSelection.Geometry.Character.PolynomialEvaluationKoszul
import QtSelection.Geometry.Character.KoszulRestriction

/-!
# Polynomial-ring Tor and the coordinate-difference complex
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace QtSelection.Geometry.Koszul

open MvPolynomial


variable (K A B : Type) [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
variable {n : ℕ} (a : Fin n → A) (b : Fin n → B)

local notation "P" => MvPolynomial (Fin n) K
local notation "D" => P ⊗[K] B
local notation "F" => A ⊗[K] B

/-- The two coordinate evaluations give their differences in the tensor
product of the coefficient algebras. -/
def polynomialCoordinateDifferences (i : Fin n) : F :=
  a i ⊗ₜ[K] (1 : B) - (1 : A) ⊗ₜ[K] b i

/-- The coordinate-difference Koszul complex viewed over the ground ring. -/
abbrev polynomialDifferenceComplex : ChainComplex (ModuleCat K) ℕ :=
  scalarComplex K (polynomialCoordinateDifferences K A B a b)

/-- The polynomial evaluation action is an extension of the ground field
action on the coefficient algebra. -/
theorem polynomialEvaluation_isScalarTower :
    let : Algebra P A := (aeval a : P →ₐ[K] A).toRingHom.toAlgebra
    IsScalarTower K P A := by
  let : Algebra P A := (aeval a : P →ₐ[K] A).toRingHom.toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun k ↦ ((aeval a : P →ₐ[K] A).commutes k).symm

/-- Specializing the polynomial extension at the first evaluation algebra
leaves the tensor product of the two coefficient algebras. -/
def polynomialShiftBaseChangeEquiv :
    let : Algebra P A := (aeval a : P →ₐ[K] A).toRingHom.toAlgebra
    let : IsScalarTower K P A := polynomialEvaluation_isScalarTower K A a
    let : Algebra P F := Algebra.TensorProduct.leftAlgebra (R := K) (S := P) (A := A) (B := B)
    D ⊗[P] A ≃ₐ[P] F := by
  let : Algebra P A := (aeval a : P →ₐ[K] A).toRingHom.toAlgebra
  let : IsScalarTower K P A := polynomialEvaluation_isScalarTower K A a
  let : Algebra P F := Algebra.TensorProduct.leftAlgebra (R := K) (S := P) (A := A) (B := B)
  exact (Algebra.TensorProduct.comm P D A).trans (Algebra.TensorProduct.cancelBaseChange K P P A B)

private theorem polynomialShiftBaseChangeEquiv_tmul (p : P) (y : B) :
    let : Algebra P A := (aeval a : P →ₐ[K] A).toRingHom.toAlgebra
    polynomialShiftBaseChangeEquiv K A B a ((p ⊗ₜ[K] y) ⊗ₜ[P] (1 : A)) =
      aeval a p ⊗ₜ[K] y := by
  let : Algebra P A := (aeval a : P →ₐ[K] A).toRingHom.toAlgebra
  let : IsScalarTower K P A := polynomialEvaluation_isScalarTower K A a
  let : Algebra P F := Algebra.TensorProduct.leftAlgebra (R := K) (S := P) (A := A) (B := B)
  change Algebra.TensorProduct.cancelBaseChange K P P A B ((1 : A) ⊗ₜ[P] (p ⊗ₜ[K] y)) = _
  rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
  rfl

/-- Tensoring the shifted-variable resolution with the first evaluation
algebra gives the two evaluations' coordinate-difference complex. -/
def polynomialEvaluationTensorIsoDifference :
    ((ModuleCat.restrictScalars (algebraMap K P)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (scalarTensorComplex P (polynomialShiftEquations K B b) (polynomialEvaluationModule K A a)) ≅
    polynomialDifferenceComplex K A B a b := by
  let : Algebra P A := (aeval a : P →ₐ[K] A).toRingHom.toAlgebra
  let : IsScalarTower K P A := polynomialEvaluation_isScalarTower K A a
  let : Algebra P F := Algebra.TensorProduct.leftAlgebra (R := K) (S := P) (A := A) (B := B)
  let : CommRing D := @Algebra.TensorProduct.instCommRing K P B
    inferInstance inferInstance inferInstance inferInstance inferInstance
  let : CommRing (D ⊗[P] A) := @Algebra.TensorProduct.instCommRing P D A
    inferInstance inferInstance inferInstance inferInstance inferInstance
  let : Algebra D (D ⊗[P] A) := Algebra.TensorProduct.leftAlgebra (R := P) (S := D) (A := D) (B := A)
  let α := polynomialShiftEquations K B b
  let β := polynomialCoordinateDifferences K A B a b
  let e := polynomialShiftBaseChangeEquiv K A B a
  have hEq : e ∘ (algebraMap D (D ⊗[P] A) ∘ α) = β := by
    funext i
    change e (((X i : P) ⊗ₜ[K] (1 : B) - (1 : P) ⊗ₜ[K] b i) ⊗ₜ[P] (1 : A)) =
      a i ⊗ₜ[K] (1 : B) - (1 : A) ⊗ₜ[K] b i
    rw [TensorProduct.sub_tmul, map_sub]
    erw [polynomialShiftBaseChangeEquiv_tmul K A B a, polynomialShiftBaseChangeEquiv_tmul K A B a]
    simp
  let e₁ := scalarTensorComplexIsoBaseChange P A α
  let e₂ := scalarComplexAlgEquivOfEquations P e _ β hEq
  let res := (ModuleCat.restrictScalars (algebraMap K P)).mapHomologicalComplex (ComplexShape.down ℕ)
  exact res.mapIso (e₁ ≪≫ e₂) ≪≫ (scalarComplexRestrictScalarsIso K P β).symm

/-- Tor over the polynomial ring of the two evaluation algebras is the
homology of their coordinate-difference complex over the coefficient field. -/
def torPolynomialEvaluationsIsoDifferenceHomology [Module.Projective K B] (d : ℕ) :
    (ModuleCat.restrictScalars (algebraMap K P)).obj
      (((Tor (ModuleCat P) d).obj (polynomialEvaluationModule K A a)).obj
        (polynomialEvaluationModule K B b)) ≅
      (polynomialDifferenceComplex K A B a b).homology d :=
  (ModuleCat.restrictScalars (algebraMap K P)).mapIso
      (torPolynomialEvaluationIsoScalarTensorHomology K B b (polynomialEvaluationModule K A a) d) ≪≫
    (restrictedHomologyIso K P
      (scalarTensorComplex P (polynomialShiftEquations K B b) (polynomialEvaluationModule K A a)) d).symm ≪≫
    HomologicalComplex.homologyMapIso (polynomialEvaluationTensorIsoDifference K A B a b) d

end QtSelection.Geometry.Koszul
