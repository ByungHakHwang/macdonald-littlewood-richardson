import QtSelection.Geometry.Character.KoszulScalarSemilinear
import QtSelection.Geometry.Character.PolynomialShiftCoefficients

/-!
# Actions on a polynomial evaluation module and its Koszul resolution
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace QtSelection.Geometry.Koszul

open MvPolynomial

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable (K B : Type u) [CommRing K] [CommRing B] [Algebra K B] {n : ℕ}

local notation "P" => MvPolynomial (Fin n) K
local notation "D" => P ⊗[K] B

variable (b : Fin n → B)

local notation "a" => polynomialShiftEquations K B b
local notation "M" => polynomialEvaluationModule K B b
local notation "I" => Ideal.span (Set.range (finEquations (polynomialShiftEquations K B b)))


variable (σ : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K) (ψ : B ≃ₐ[K] B)

local notation "T" => ModuleCat.restrictScalars σ.toRingHom
local notation "τ" => (Algebra.TensorProduct.congr σ ψ).toRingEquiv
local notation "hτ" => polynomialShiftCongr_comp_algebraMap K B σ ψ

variable (hEval : ∀ p : MvPolynomial (Fin n) K, aeval b (σ p) = ψ (aeval b p))

/-- Evaluation covariance equips the actual coefficient algebra with the
semilinear operator induced by the polynomial automorphism. -/
def polynomialEvaluationAutomorphism : M ⟶ (T).obj M := by
  let : Algebra P B := (aeval b : P →ₐ[K] B).toRingHom.toAlgebra
  let f : B →ₛₗ[σ.toRingHom] B :=
    { toFun := ψ
      map_add' := map_add ψ
      map_smul' := fun p y ↦ by
        change ψ ((aeval b : P →ₐ[K] B) p * y) = (aeval b : P →ₐ[K] B) (σ p) * ψ y
        rw [map_mul, hEval] }
  exact ModuleCat.semilinearMapAddEquiv σ.toRingHom (ModuleCat.of P B) (ModuleCat.of P B) f

@[simp]
theorem polynomialEvaluationAutomorphism_apply (y : B) :
    polynomialEvaluationAutomorphism K B b σ ψ hEval (show M from y) = ψ y :=
  rfl

variable (hi : Ideal.span (Set.range (finEquations (((Algebra.TensorProduct.congr σ ψ).toRingEquiv) ∘
  polynomialShiftEquations K B b))) ≤ Ideal.span (Set.range (finEquations (polynomialShiftEquations K B b))))

/-- The shifted-variable quotient identification intertwines the two
semilinear operators, by evaluation on the polynomial factor. -/
theorem polynomialShiftQuotientIso_semilinear :
    scalarEquationQuotientAutomorphism σ.toRingEquiv τ hτ a hi ≫
        (T).map (polynomialShiftQuotientIso K B b).hom =
      (polynomialShiftQuotientIso K B b).hom ≫ polynomialEvaluationAutomorphism K B b σ ψ hEval := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective («I» := I) (show D ⧸ I from z)
  let e := (polynomialShiftQuotientIso K B b).hom
  change e (Ideal.Quotient.mk I (τ x)) = ψ (e (Ideal.Quotient.mk I x))
  rw [polynomialShiftQuotientIso_hom_mk, polynomialShiftQuotientIso_hom_mk]
  exact DFunLike.congr_fun (polynomialShiftCongr_eval K B b σ ψ hEval) x

section Resolution

variable [Module.Projective K B]

/-- The shifted Koszul complex with its evaluated augmentation is a
projective resolution of the literal polynomial evaluation module. -/
def polynomialEvaluationProjectiveResolution : ProjectiveResolution M := by
  let : Module.Projective P D := Module.Projective.tensorProduct
  let Q := scalarProjectiveResolutionOfIsWeaklyRegular P a (polynomialShiftEquations_isWeaklyRegular K B b)
  let e := polynomialShiftQuotientIso K B b
  exact
    { complex := Q.complex
      projective := Q.projective
      π := Q.π ≫ ((ChainComplex.single₀ (ModuleCat.{u} P)).mapIso e).hom
      quasiIso := inferInstance }

@[simp]
theorem polynomialEvaluationProjectiveResolution_π_zero :
    (polynomialEvaluationProjectiveResolution K B b).π.f 0 =
      (scalarAugmentationChainMap P a).f 0 ≫ (polynomialShiftQuotientIso K B b).hom := by
  simp only [polynomialEvaluationProjectiveResolution, HomologicalComplex.comp_f,
    Functor.mapIso_hom, ChainComplex.single₀_map_f_zero]
  rfl

variable (f : (KoszulFin.{u} n → MvPolynomial (Fin n) K ⊗[K] B) →ₗ[MvPolynomial (Fin n) K ⊗[K] B]
  (KoszulFin.{u} n → MvPolynomial (Fin n) K ⊗[K] B))
variable (hf : (coordinateCovector (finEquations (polynomialShiftEquations K B b))).comp f =
  coordinateCovector (finEquations (((Algebra.TensorProduct.congr σ ψ).toRingEquiv) ∘ polynomialShiftEquations K B b)))

include hi in
/-- The scalar Koszul lift induces the actual evaluation automorphism
through the augmentation in degree zero. -/
theorem polynomialEvaluationKoszulAutomorphism_augmentation :
    let Q := polynomialEvaluationProjectiveResolution K B b
    let φ := scalarComplexAutomorphism σ.toRingEquiv τ hτ a f hf
    let g := polynomialEvaluationAutomorphism K B b σ ψ hEval
    φ.f 0 ≫ (T).map (Q.π.f 0) = Q.π.f 0 ≫ g := by
  dsimp only
  rw [polynomialEvaluationProjectiveResolution_π_zero, Functor.map_comp, ← Category.assoc,
    scalarComplexAutomorphism_augmentation σ.toRingEquiv τ hτ a f hf hi,
    Category.assoc, polynomialShiftQuotientIso_semilinear K B b σ ψ hEval hi,
    ← Category.assoc]

end Resolution

end QtSelection.Geometry.Koszul
