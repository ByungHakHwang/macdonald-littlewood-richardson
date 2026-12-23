import QtSelection.Geometry.Character.PolynomialDifferenceGroundEquivariance

/-!
# Native polynomial Tor action and coordinate-difference homology
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Koszul

open Character (leftDerivedPostcompIso leftDerivedPostcompIso_hom_comp postcompHomologyIso)

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "shape" => ComplexShape.down ℕ

set_option hygiene false
local notation "P" => MvPolynomial (Fin n) K
local notation "D" => P ⊗[K] B
local notation "s" => polynomialShiftEquations K B b
local notation "res" => ModuleCat.restrictScalars (algebraMap K P)
local notation "Q" => polynomialEvaluationProjectiveResolution K B b
local notation "E" => polynomialEvaluationModule K A a
local notation "J" => tensorLeft E
local notation "e" => polynomialEvaluationTensorIsoDifference K A B a b
local notation "L" => scalarTensorComplex P s E
local notation "c" => (Functor.mapHomologicalComplexCompIso (Iso.refl ((J) ⋙ res)) shape).symm.app (Q).complex
local notation "v" => polynomialEvaluationAutomorphism K A a σ ψA hA
local notation "g" => polynomialEvaluationAutomorphism K B b σ ψB hB
local notation "τ" => (Algebra.TensorProduct.congr σ ψB : D ≃ₐ[K] D).toRingEquiv
local notation "hτ" => polynomialShiftCongr_comp_algebraMap K B σ ψB
local notation "φ" => scalarComplexAutomorphism σ.toRingEquiv τ hτ s
  (polynomialShiftWeightedCoordinateMap K B π w)
  (polynomialShiftWeightedCoordinateMap_covector K B b σ ψB π w hσ hB)
local notation "Tg" => groundTensorTwoSlotResolutionAction σ E v Q φ
local notation "U" => polynomialDifferenceWeightedChain K A B a b σ ψA ψB π w hσ hA hB
set_option hygiene true

variable (K A B : Type) [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
variable [Module.Projective K B] {n : ℕ} (a : Fin n → A) (b : Fin n → B)

variable (σ : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K) (ψA : A ≃ₐ[K] A) (ψB : B ≃ₐ[K] B)
variable (π : Equiv.Perm (Fin n)) (w : Fin n → K)
variable (hσ : ∀ i, σ (X i) = C (w i) * X (π i))
variable (hA : ∀ p : MvPolynomial (Fin n) K, (aeval a : MvPolynomial (Fin n) K →ₐ[K] A) (σ p) = ψA ((aeval a : MvPolynomial (Fin n) K →ₐ[K] A) p))

variable (hB : ∀ p : MvPolynomial (Fin n) K, (aeval b : MvPolynomial (Fin n) K →ₐ[K] B) (σ p) = ψB ((aeval b : MvPolynomial (Fin n) K →ₐ[K] B) p))

/-- The native two-variable action on literal polynomial Tor with scalars
restricted to the ground ring. -/
def polynomialEvaluationsTorAction (d : ℕ) :
    (res).obj (((Tor (ModuleCat P) d).obj E).obj (polynomialEvaluationModule K B b)) ⟶
    (res).obj (((Tor (ModuleCat P) d).obj E).obj (polynomialEvaluationModule K B b)) :=
  groundTwoSlotTorAction σ E v g d

private theorem groundPolynomialTorResolutionIso_comparison (d : ℕ) :
    (groundTwoSlotTorResolutionIso (K := K) E Q d).hom ≫ HomologicalComplex.homologyMap (c).hom d =
      (res).map (torPolynomialEvaluationIsoScalarTensorHomology K B b E d).hom ≫
        (restrictedHomologyIso K P L d).inv := by
  rw [torPolynomialEvaluationIsoScalarTensorHomology_eq_projectiveResolution]
  let k := (leftDerivedPostcompIso (J) res d).app (polynomialEvaluationModule K B b)
  let h := restrictedHomologyIso K P L d
  let i := (Q).isoLeftDerivedObj J d
  let u := HomologicalComplex.homologyMap (c).hom d
  let j := (Q).isoLeftDerivedObj ((J) ⋙ res) d
  apply (cancel_epi k.hom).mp
  apply (cancel_mono h.hom).mp
  change (k.hom ≫ (k.inv ≫ j.hom) ≫ u) ≫ h.hom =
    (k.hom ≫ (res).map i.hom ≫ h.inv) ≫ h.hom
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact (leftDerivedPostcompIso_hom_comp J res Q d).symm

/-- Under the canonical polynomial Tor comparison, simultaneous actions on
the two evaluation algebras give the weighted coordinate-difference action. -/
theorem torPolynomialEvaluationsIsoDifferenceHomology_weighted (d : ℕ) :
    polynomialEvaluationsTorAction K A B a b σ ψA ψB hA hB d ≫
        (torPolynomialEvaluationsIsoDifferenceHomology K A B a b d).hom =
      (torPolynomialEvaluationsIsoDifferenceHomology K A B a b d).hom ≫
        HomologicalComplex.homologyMap U d := by
  let r := (groundTwoSlotTorResolutionIso (K := K) E Q d).hom
  let hc := HomologicalComplex.homologyMap (c).hom d
  let hj := HomologicalComplex.homologyMap (e).hom d
  have hIso : (torPolynomialEvaluationsIsoDifferenceHomology K A B a b d).hom = r ≫ hc ≫ hj := by
    rw [← Category.assoc, groundPolynomialTorResolutionIso_comparison K A B a b d]
    rfl
  have hGround := groundTwoSlotTorAction_resolutionIso σ E v g Q φ
    (polynomialEvaluationWeightedKoszulAutomorphism_augmentation K B b σ ψB π w hσ hB) d
  have hChain := congrArg (fun f ↦ HomologicalComplex.homologyMap f d)
    (polynomialEvaluationTensorIsoDifference_weighted K A B a b σ ψA ψB π w hσ hA hB)
  simp only [HomologicalComplex.homologyMap_comp] at hChain
  let f := polynomialEvaluationsTorAction K A B a b σ ψA ψB hA hB d
  let t := HomologicalComplex.homologyMap (Tg) d
  let u := HomologicalComplex.homologyMap (U) d
  change f ≫ r = r ≫ t at hGround
  change t ≫ hc ≫ hj = (hc ≫ hj) ≫ u at hChain
  rw [hIso]
  change f ≫ r ≫ hc ≫ hj = (r ≫ hc ≫ hj) ≫ u
  calc
    _ = (f ≫ r) ≫ (hc ≫ hj) := (Category.assoc _ _ _).symm
    _ = (r ≫ t) ≫ (hc ≫ hj) := congrArg (· ≫ (hc ≫ hj)) hGround
    _ = r ≫ ((hc ≫ hj) ≫ u) := (Category.assoc _ _ _).trans (congrArg (r ≫ ·) hChain)
    _ = _ := (Category.assoc _ _ _).symm

end QtSelection.Geometry.Koszul
