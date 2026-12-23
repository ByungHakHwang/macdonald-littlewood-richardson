import QtSelection.Geometry.Character.PolynomialEvaluationWeightedKoszul
import QtSelection.Geometry.Character.ScalarTwistTensor
import QtSelection.Geometry.Character.TwoSlotTorAction

/-!
# The two-slot Tor action computed by the polynomial evaluation resolution
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace QtSelection.Geometry.Koszul

open MvPolynomial
open Character (homologyPostcompIso)

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

section TensorAction

local notation "shape" => ComplexShape.down ℕ

variable {R : Type u} [CommRing R] (σ : R ≃+* R)

local notation "Tw" => ModuleCat.restrictScalars σ.toRingHom

variable (M N : ModuleCat.{u} R) (Q : ProjectiveResolution N)

/-- The tensor action of simultaneous semilinear lifts applies the specified
operators to the two factors of a pure tensor. -/
theorem tensorTwoSlotResolutionAction_scalarTwist_f_tmul
    (v : M ⟶ (Tw).obj M)
    (φ : Q.complex ⟶ ((Tw).mapHomologicalComplex shape).obj Q.complex)
    (d : ℕ) (x : M) (z : Q.complex.X d) :
    (tensorTwoSlotResolutionAction σ M (scalarTwistTensorLeftIso σ M).symm Q v φ).f d (x ⊗ₜ[R] z) =
      (show M from v x) ⊗ₜ[R] (show Q.complex.X d from φ.f d z) := by
  change (scalarTwistTensorIso σ M (Q.complex.X d)).inv
      (v x ⊗ₜ[R] φ.f d z) = _
  exact scalarTwistTensorIso_inv_tmul σ M (Q.complex.X d) (v x) (φ.f d z)

end TensorAction

section ResolutionComparison

set_option hygiene false
local notation "P" => MvPolynomial (Fin n) K
local notation "D" => P ⊗[K] B
local notation "a" => polynomialShiftEquations K B b
local notation "Tw" => ModuleCat.restrictScalars σ.toRingHom
local notation "τ" => (Algebra.TensorProduct.congr σ ψ).toRingEquiv
local notation "hτ" => polynomialShiftCongr_comp_algebraMap K B σ ψ
set_option hygiene true

variable (K B : Type u) [CommRing K] [CommRing B] [Algebra K B] [Module.Projective K B] {n : ℕ}
variable (b : Fin n → B)

/-- The literal polynomial Tor comparison is the one from the evaluation
resolution with its actual augmentation. -/
theorem torPolynomialEvaluationIsoScalarTensorHomology_eq_projectiveResolution
    (M : ModuleCat.{u} P) (d : ℕ) :
    torPolynomialEvaluationIsoScalarTensorHomology K B b M d =
      (polynomialEvaluationProjectiveResolution K B b).isoLeftDerivedObj (tensorLeft M) d := by
  let : Module.Projective P D := Module.Projective.tensorProduct
  let F := tensorLeft M
  let E := polynomialShiftQuotientIso K B b
  let U := polynomialEvaluationProjectiveResolution K B b
  let V := scalarProjectiveResolutionOfIsWeaklyRegular P a (polynomialShiftEquations_isWeaklyRegular K B b)
  let e : U.complex ⟶ V.complex := 𝟙 U.complex
  have hLift : e.f 0 ≫ V.π.f 0 = U.π.f 0 ≫ E.inv := by
    change (𝟙 _) ≫ (scalarAugmentationChainMap P a).f 0 =
      (polynomialEvaluationProjectiveResolution K B b).π.f 0 ≫ E.inv
    rw [Category.id_comp, polynomialEvaluationProjectiveResolution_π_zero, Category.assoc, E.hom_inv_id]
    exact (Category.comp_id _).symm
  have h := ProjectiveResolution.isoLeftDerivedObj_hom_naturality E.inv U V e hLift F d
  apply Iso.ext
  change (F.leftDerived d).map E.inv ≫ (V.isoLeftDerivedObj F d).hom = (U.isoLeftDerivedObj F d).hom
  let G := F.mapHomologicalComplex (ComplexShape.down ℕ) ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{u} P) (ComplexShape.down ℕ) d
  have hId : G.map e = 𝟙 (G.obj U.complex) := G.map_id U.complex
  exact h.trans ((congrArg ((U.isoLeftDerivedObj F d).hom ≫ ·) hId).trans (Category.comp_id _))

variable (σ : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K) (ψ : B ≃ₐ[K] B)
variable (π : Equiv.Perm (Fin n)) (w : Fin n → K)
variable (hσ : ∀ i, σ (X i) = C (w i) * X (π i))
variable (hEval : ∀ p : MvPolynomial (Fin n) K, aeval b (σ p) = ψ (aeval b p))

/-- The weighted evaluation automorphism on the second variable and any
compatible semilinear first-variable map act on literal polynomial Tor by
the corresponding tensor chain map of the shifted resolution. -/
theorem torPolynomialEvaluationIsoScalarTensorHomology_semilinear
    (M : ModuleCat.{u} P) (v : M ⟶ (Tw).obj M) (d : ℕ) :
    let Q := polynomialEvaluationProjectiveResolution K B b
    let e := torPolynomialEvaluationIsoScalarTensorHomology K B b M d
    let φ := scalarComplexAutomorphism σ.toRingEquiv τ hτ a
      (polynomialShiftWeightedCoordinateMap K B π w)
      (polynomialShiftWeightedCoordinateMap_covector K B b σ ψ π w hσ hEval)
    let g := polynomialEvaluationAutomorphism K B b σ ψ hEval
    let c := (scalarTwistTensorLeftIso σ.toRingEquiv M).symm
    torTwoSlotSemilinearAction σ.toRingEquiv M c v g d ≫ (Tw).map e.hom =
      e.hom ≫ HomologicalComplex.homologyMap
        (tensorTwoSlotResolutionAction σ.toRingEquiv M c Q v φ) d ≫
        (homologyPostcompIso Tw d).hom.app (scalarTensorComplex P a M) := by
  dsimp only
  rw [torPolynomialEvaluationIsoScalarTensorHomology_eq_projectiveResolution K B b M d]
  exact torTwoSlotSemilinearAction_isoLeftDerivedObj σ.toRingEquiv M (scalarTwistTensorLeftIso σ.toRingEquiv M).symm
    (polynomialEvaluationProjectiveResolution K B b) v (polynomialEvaluationAutomorphism K B b σ ψ hEval) _
    (polynomialEvaluationWeightedKoszulAutomorphism_augmentation K B b σ ψ π w hσ hEval) d

end ResolutionComparison

end QtSelection.Geometry.Koszul
