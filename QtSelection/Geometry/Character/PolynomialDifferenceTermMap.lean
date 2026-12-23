import QtSelection.Geometry.Character.PolynomialDifferenceTor
import QtSelection.Geometry.Character.PointKoszulCoefficientComparison

/-!
# Coefficient evaluation on each term of the polynomial Tor comparison
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Koszul

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable (K A B : Type) [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

local notation "W" => A ⊗[K] B

variable {n : ℕ} (a : Fin n → A) (b : Fin n → B)

local notation "P" => MvPolynomial (Fin n) K
local notation "D" => P ⊗[K] B
local notation "ι" => KoszulFin.{0} n

local notation "e" => polynomialShiftBaseChangeEquiv K A B a
local notation "s" => polynomialShiftEquations K B b

/-- Evaluating the shifted polynomial coefficients in the joint fibre. -/
def polynomialDifferenceSpecialize : D →ₐ[K] W :=
  Algebra.TensorProduct.map (aeval a) (AlgHom.id K B)

local notation "f" => polynomialDifferenceSpecialize K A B a

private theorem polynomialShiftBaseChangeEquiv_tmul_one (z : D) :
    let : Algebra P A := (aeval a : P →ₐ[K] A).toRingHom.toAlgebra
    e (z ⊗ₜ[P] (1 : A)) = f z := by
  let : Algebra P A := (aeval a : P →ₐ[K] A).toRingHom.toAlgebra
  let : IsScalarTower K P A := polynomialEvaluation_isScalarTower K A a
  let : Algebra P W := Algebra.TensorProduct.leftAlgebra (R := K) (S := P) («A» := A) («B» := B)
  induction z using TensorProduct.inductionOn with
  | tmul p y =>
    change Algebra.TensorProduct.cancelBaseChange K P P A B ((1 : A) ⊗ₜ[P] (p ⊗ₜ[K] y)) = _
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
    rfl
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]

private theorem polynomialShiftBaseChangeEquiv_one_tmul (x : A) :
    let : Algebra P A := (aeval a : P →ₐ[K] A).toRingHom.toAlgebra
    e ((1 : D) ⊗ₜ[P] x) = x ⊗ₜ[K] (1 : B) := by
  let : Algebra P A := (aeval a : P →ₐ[K] A).toRingHom.toAlgebra
  let : IsScalarTower K P A := polynomialEvaluation_isScalarTower K A a
  let : Algebra P W := Algebra.TensorProduct.leftAlgebra (R := K) (S := P) («A» := A) («B» := B)
  change Algebra.TensorProduct.cancelBaseChange K P P A B (x ⊗ₜ[P] ((1 : P) ⊗ₜ[K] (1 : B))) = _
  rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]

private theorem scalarComplexAlgEquivOfEquations_term {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] {m : ℕ} (g : S ≃ₐ[R] T) (u : Fin m → S) (v : Fin m → T)
    (h : g ∘ u = v) (p : ℕ) (x : grade S (KoszulFin.{0} m) p) :
    (scalarComplexAlgEquivOfEquations R g u v h).hom.f p x = gradeMapCoefficients g.toAlgHom p x := by
  subst v
  rfl

/-- On pure tensors, the polynomial Tor chain comparison evaluates each
subset coefficient and multiplies by the first evaluation coefficient. -/
theorem polynomialEvaluationTensorIsoDifference_hom_f_tmul
    (d : ℕ) (x : A) (z : grade D ι d) :
    let : Algebra P A := (aeval a : P →ₐ[K] A).toRingHom.toAlgebra
    (polynomialEvaluationTensorIsoDifference K A B a b).hom.f d
        (x ⊗ₜ[P] (show (scalarComplex P s).X d from z)) =
      (x ⊗ₜ[K] (1 : B)) • (gradeMapCoefficients f d z : grade W ι d) := by
  let : Algebra P A := (aeval a : P →ₐ[K] A).toRingHom.toAlgebra
  let : IsScalarTower K P A := polynomialEvaluation_isScalarTower K A a
  let : Algebra P W := Algebra.TensorProduct.leftAlgebra (R := K) (S := P) («A» := A) («B» := B)
  let : CommRing D := @Algebra.TensorProduct.instCommRing K P B
    inferInstance inferInstance inferInstance inferInstance inferInstance
  let : CommRing (D ⊗[P] A) := @Algebra.TensorProduct.instCommRing P D A
    inferInstance inferInstance inferInstance inferInstance inferInstance
  let : Algebra D (D ⊗[P] A) := Algebra.TensorProduct.leftAlgebra (R := P) (S := D) («A» := D) («B» := A)
  let s' : Fin n → (D ⊗[P] A) := algebraMap D (D ⊗[P] A) ∘ s
  let q := polynomialCoordinateDifferences K A B a b
  have he : e ∘ s' = q := by
    funext i
    change e (s i ⊗ₜ[P] (1 : A)) = _
    erw [polynomialShiftBaseChangeEquiv_tmul_one K A B a]
    simp [polynomialDifferenceSpecialize, polynomialShiftEquations, q, polynomialCoordinateDifferences]
  let x' : polynomialEvaluationModule K A a := x
  let z' : (scalarComplex P s).X d := z
  simp only [polynomialEvaluationTensorIsoDifference, Iso.trans_hom, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f, Functor.mapIso_hom, Iso.symm_hom, ModuleCat.comp_apply]
  change (scalarComplexAlgEquivOfEquations P e s' q he).hom.f d
    (scalarTensorGradeEquiv P A s d (x' ⊗ₜ[P] z')) = _
  rw [scalarComplexAlgEquivOfEquations_term]
  change gradeMapCoefficients (e).toAlgHom d (scalarTensorGradeEquiv P A s d (x ⊗ₜ[P] z')) = _
  rw [scalarTensorGradeEquiv_tmul]
  apply Subtype.ext
  ext u
  simp only [gradeMapCoefficients_val, Submodule.coe_smul, Finsupp.mapRange_apply,
    Finsupp.smul_apply, smul_eq_mul, map_mul, AlgEquiv.coe_toAlgHom, gradeCoefficientMap_val]
  rw [polynomialShiftBaseChangeEquiv_one_tmul K A B a]
  exact congrArg (fun t : W ↦ (x ⊗ₜ[K] (1 : B)) * t)
    (polynomialShiftBaseChangeEquiv_tmul_one K A B a (z.1 u))

end QtSelection.Geometry.Koszul
