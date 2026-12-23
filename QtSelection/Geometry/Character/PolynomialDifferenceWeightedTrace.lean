import QtSelection.Geometry.Character.PolynomialDifferenceTorAction
import QtSelection.Geometry.Character.WeightedKoszulChainTrace

/-!
# Traces of weighted polynomial evaluation maps
-/

noncomputable section

open CategoryTheory MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Koszul

set_option backward.isDefEq.respectTransparency false

/-- The trace of a coefficient and matrix action factors into its coefficient
trace and the exterior trace of the coordinate matrix. -/
theorem trace_scalarComplexCoefficientMatrixEnd
    (K W : Type) [Field K] [CommRing W] [Algebra K W] [Module.Finite K W]
    {n : ℕ} (b : Fin n → W) (ψ : W →ₐ[K] W)
    (M : Matrix (KoszulFin.{0} n) (KoszulFin.{0} n) K)
    (hM : (coordinateCovector (finEquations b)).comp
        (Matrix.toLin (Pi.basisFun W _) (Pi.basisFun W _) (M.map (algebraMap K W))) =
      coordinateCovector (finEquations (ψ ∘ b))) (d : ℕ) :
    LinearMap.trace K ((scalarComplex K b).X d) ((scalarComplexCoefficientMatrixEnd K W b ψ M hM).f d).hom =
      LinearMap.trace K W ψ.toLinearMap * LinearMap.trace K (⋀[K]^d (KoszulFin.{0} n → K))
        (exteriorPower.map d (Matrix.toLin (Pi.basisFun K _) (Pi.basisFun K _) M)) := by
  let V := (scalarComplex K b).X d
  let e := scalarComplexTermGradeEquiv K W b d
  let f := ((scalarComplexCoefficientMatrixEnd K W b ψ M hM).f d).hom
  have hConj : e.conj f =
      (gradeMap W (KoszulFin.{0} n) d
        (Matrix.toLin (Pi.basisFun W _) (Pi.basisFun W _) (M.map (algebraMap K W)))).restrictScalars K ∘ₗ
        gradeMapCoefficients ψ d := by
    apply LinearMap.ext
    intro x
    exact scalarComplexCoefficientMatrixEnd_f_apply K W b ψ M hM d x
  calc
    _ = LinearMap.trace K (grade W (KoszulFin.{0} n) d) (e.conj f) :=
      (@LinearMap.trace_conj' K _ V V.isAddCommGroup V.isModule (grade W (KoszulFin.{0} n) d)
        (grade W (KoszulFin.{0} n) d).addCommGroup _ f e).symm
    _ = _ := by
      rw [hConj]
      exact trace_gradeWeightedMap K W ψ M d

variable (K A B : Type) [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
variable {n : ℕ} (a : Fin n → A) (b : Fin n → B)

local notation "W" => A ⊗[K] B
local notation "Cplx" => polynomialDifferenceComplex K A B a b

variable (σ : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K) (ψA : A ≃ₐ[K] A) (ψB : B ≃ₐ[K] B)
variable (π : Equiv.Perm (Fin n)) (w : Fin n → K)
variable (hσ : ∀ i, σ (X i) = C (w i) * X (π i))
variable (hA : ∀ p : MvPolynomial (Fin n) K, (aeval a : MvPolynomial (Fin n) K →ₐ[K] A) (σ p) = ψA ((aeval a : MvPolynomial (Fin n) K →ₐ[K] A) p))
variable (hB : ∀ p : MvPolynomial (Fin n) K, (aeval b : MvPolynomial (Fin n) K →ₐ[K] B) (σ p) = ψB ((aeval b : MvPolynomial (Fin n) K →ₐ[K] B) p))

local notation "U" => polynomialDifferenceWeightedChain K A B a b σ ψA ψB π w hσ hA hB
local notation "M" => polynomialDifferenceWeightedMatrix π w

/-- The weighted evaluation action on a term of the polynomial difference
complex factors through the two coefficient maps and the variable matrix. -/
theorem trace_polynomialDifferenceWeightedChain [Module.Finite K W] (d : ℕ) :
    LinearMap.trace K ((Cplx).X d) ((U).f d).hom =
      LinearMap.trace K W (Algebra.TensorProduct.congr ψA ψB).toAlgHom.toLinearMap *
        LinearMap.trace K (⋀[K]^d (KoszulFin.{0} n → K))
          (exteriorPower.map d (Matrix.toLin (Pi.basisFun K _) (Pi.basisFun K _) M)) := by
  unfold polynomialDifferenceWeightedChain
  apply trace_scalarComplexCoefficientMatrixEnd

/-- The weighted action on literal polynomial Tor has the same trace as
its action on the coordinate-difference homology. -/
theorem trace_polynomialEvaluationsTorAction_eq_weighted_homology (d : ℕ) :
    LinearMap.trace K _ (polynomialEvaluationsTorAction K A B a b σ ψA ψB hA hB d).hom =
      LinearMap.trace K ((Cplx).homology d) (HomologicalComplex.homologyMap U d).hom := by
  let j := torPolynomialEvaluationsIsoDifferenceHomology K A B a b d
  let e := j.toLinearEquiv
  let f := polynomialEvaluationsTorAction K A B a b σ ψA ψB hA hB d
  let g := HomologicalComplex.homologyMap U d
  have hfg : f ≫ j.hom = j.hom ≫ g :=
    torPolynomialEvaluationsIsoDifferenceHomology_weighted K A B a b σ ψA ψB π w hσ hA hB d
  have hComm : e.toLinearMap.comp f.hom = g.hom.comp e.toLinearMap :=
    ModuleCat.hom_ext_iff.mp hfg
  have hConj : e.conj f.hom = g.hom := by
    rw [LinearEquiv.conj_apply, hComm, LinearMap.comp_assoc]
    ext x
    simp
  rw [← hConj, LinearMap.trace_conj']

end QtSelection.Geometry.Koszul
