import QtSelection.Geometry.Character.PolynomialDifferenceTermMap
import QtSelection.Geometry.Character.PolynomialEvaluationTorAction
import QtSelection.Geometry.Character.PointKoszulWeightedChain
import QtSelection.Geometry.Character.TwoSlotTorGroundAction

/-!
# Polynomial Tor action on the joint coordinate-difference complex
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Koszul

open Character (homologyPostcompIso postcompHomologyIso leftDerivedPostcompIso_hom_comp)

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

set_option hygiene false
local notation "W" => A ⊗[K] B
local notation "P" => MvPolynomial (Fin n) K
local notation "D" => P ⊗[K] B
local notation "I" => KoszulFin.{0} n
local notation "s" => polynomialShiftEquations K B b
local notation "q" => polynomialCoordinateDifferences K A B a b
local notation "f" => polynomialDifferenceSpecialize K A B a
local notation "τ" => (Algebra.TensorProduct.congr σ ψB : D ≃ₐ[K] D).toRingEquiv
local notation "ψ" => (Algebra.TensorProduct.congr ψA ψB : W ≃ₐ[K] W).toAlgHom
local notation "hτ" => polynomialShiftCongr_comp_algebraMap K B σ ψB
local notation "φ" => scalarComplexAutomorphism σ.toRingEquiv τ hτ s
  (polynomialShiftWeightedCoordinateMap K B π w)
  (polynomialShiftWeightedCoordinateMap_covector K B b σ ψB π w hσ hB)
local notation "Q" => polynomialEvaluationProjectiveResolution K B b
local notation "E" => polynomialEvaluationModule K A a
local notation "v" => polynomialEvaluationAutomorphism K A a σ ψA hA
local notation "shape" => ComplexShape.down ℕ
local notation "res" => ModuleCat.restrictScalars (algebraMap K P)
local notation "J" => tensorLeft E
local notation "e" => polynomialEvaluationTensorIsoDifference K A B a b
local notation "c" => (Functor.mapHomologicalComplexCompIso (Iso.refl ((J) ⋙ res)) shape).symm.app (Q).complex
local notation "Tg" => groundTensorTwoSlotResolutionAction σ E v Q φ
set_option hygiene true

variable (K A B : Type) [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

variable {n : ℕ} (a : Fin n → A) (b : Fin n → B)

variable (σ : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K) (ψA : A ≃ₐ[K] A) (ψB : B ≃ₐ[K] B)

variable (π : Equiv.Perm (Fin n)) (w : Fin n → K)
variable (hσ : ∀ i, σ (X i) = C (w i) * X (π i))
variable (hA : ∀ p : MvPolynomial (Fin n) K, (aeval a : MvPolynomial (Fin n) K →ₐ[K] A) (σ p) = ψA ((aeval a : MvPolynomial (Fin n) K →ₐ[K] A) p))
variable (hB : ∀ p : MvPolynomial (Fin n) K, (aeval b : MvPolynomial (Fin n) K →ₐ[K] B) (σ p) = ψB ((aeval b : MvPolynomial (Fin n) K →ₐ[K] B) p))

variable {K} in
/-- The equation matrix over the ground ring of a weighted permutation
of the polynomial variables. -/
def polynomialDifferenceWeightedMatrix (π : Equiv.Perm (Fin n)) (w : Fin n → K) : Matrix I I K :=
  equationWeightedPermutationMatrix ((Equiv.ulift : I ≃ Fin n).symm.permCongr π) (fun i ↦ w i.down)

local notation "M" => polynomialDifferenceWeightedMatrix π w
private abbrev differenceMatrixLin (R : Type) [CommRing R] {k : ℕ}
    (N : Matrix (KoszulFin.{0} k) (KoszulFin.{0} k) R) :=
  Matrix.toLin (Pi.basisFun R _) (Pi.basisFun R _) N

include σ hA in
private theorem polynomialDifferenceSpecialize_semiconj :
    Function.Semiconj (f) (τ) (ψ) := by
  have h : (f).comp (Algebra.TensorProduct.congr σ ψB).toAlgHom = (ψ).comp (f) := by
    apply Algebra.TensorProduct.ext'
    intro p y
    simp [polynomialDifferenceSpecialize, hA]
  exact DFunLike.congr_fun h

private theorem polynomialDifferenceSpecialize_equations (i : I) : f (finEquations s i) = finEquations q i := by
  simp [finEquations, polynomialDifferenceSpecialize, polynomialShiftEquations, polynomialCoordinateDifferences]

private theorem polynomialShiftWeightedCoordinateMap_eq :
    polynomialShiftWeightedCoordinateMap K B π w = differenceMatrixLin D ((M).map (algebraMap K D)) := by
  rw [polynomialDifferenceWeightedMatrix, equationWeightedPermutationMatrix_map]
  rfl

private theorem polynomialDifferenceWeightedMatrix_specialize :
    ((M).map (algebraMap K D)).map (f) = (M).map (algebraMap K W) := by
  ext i j
  exact (f).commutes ((M) i j)

include σ hσ hA hB in
private theorem polynomialDifferenceWeightedCovector :
    (coordinateCovector (finEquations q)).comp (differenceMatrixLin W ((M).map (algebraMap K W))) =
      coordinateCovector (finEquations ((ψ) ∘ q)) := by
  apply (Pi.basisFun W I).ext
  intro i
  have he := polynomialDifferenceSpecialize_equations K A B a b
  have hs := polynomialDifferenceSpecialize_semiconj K A B a σ ψA ψB hA
  have hw := polynomialShiftCongr_equations K B b σ ψB π w hσ hB i.down
  let ρ := (Equiv.ulift : I ≃ Fin n).symm.permCongr π
  have hk := congrArg (f) hw
  simp only [map_mul, AlgHom.commutes] at hk
  change f (τ (finEquations s i)) =
    algebraMap K W (w i.down) * f (finEquations s (ρ i)) at hk
  rw [hs (finEquations s i), he i, he (ρ i)] at hk
  rw [LinearMap.comp_apply, polynomialDifferenceWeightedMatrix, equationWeightedPermutationMatrix_map,
    equationWeightedPermutationMatrix_apply_basis, map_smul,
    coordinateCovector_apply_basis, coordinateCovector_apply_basis]
  exact hk.symm

/-- The specialized action of a weighted permutation on the joint
evaluation complex uses the two evaluation automorphisms on coefficients. -/
def polynomialDifferenceWeightedChain :
    polynomialDifferenceComplex K A B a b ⟶ polynomialDifferenceComplex K A B a b :=
  scalarComplexCoefficientMatrixEnd K W q ψ M
    (polynomialDifferenceWeightedCovector K A B a b σ ψA ψB π w hσ hA hB)

variable [Module.Projective K B]

local notation "U" => polynomialDifferenceWeightedChain K A B a b σ ψA ψB π w hσ hA hB

private theorem polynomialDifferenceWeightedChain_tmul (p : ℕ) (x : A) (z : grade D I p) :
    let : Algebra P A := (aeval a : P →ₐ[K] A).toRingHom.toAlgebra
    (e).hom.f p ((Tg).f p ((show E from x) ⊗ₜ[P] (show (Q).complex.X p from z))) =
      (U).f p ((e).hom.f p ((show E from x) ⊗ₜ[P] (show (Q).complex.X p from z))) := by
  let : Algebra P A := (aeval a : P →ₐ[K] A).toRingHom.toAlgebra
  rw [groundTensorTwoSlotResolutionAction_f_tmul]
  let N := (M).map (algebraMap K D)
  let y : grade D I p := gradeCoefficientTwist τ p z
  let z' : grade D I p := gradeMap D I p (differenceMatrixLin D N) y
  have hz : (φ).f p (show (Q).complex.X p from z) = z' := by
    change gradeMap D I p (polynomialShiftWeightedCoordinateMap K B π w) y = z'
    rw [polynomialShiftWeightedCoordinateMap_eq K B π w]
  have hx : v (show E from x) = ψA x := rfl
  change (e).hom.f p
      ((show E from v (show E from x)) ⊗ₜ[P] (show (Q).complex.X p from (φ).f p (show (Q).complex.X p from z))) = _
  rw [hx, hz]
  rw [polynomialEvaluationTensorIsoDifference_hom_f_tmul K A B a b p (ψA x) z',
    polynomialEvaluationTensorIsoDifference_hom_f_tmul K A B a b p x z]
  rw [show gradeMapCoefficients (f) p z' = gradeMap W I p (differenceMatrixLin W ((M).map (algebraMap K W)))
      (gradeMapCoefficients (ψ) p (gradeMapCoefficients (f) p z)) by
    change gradeMapCoefficients (f) p (gradeMap D I p (differenceMatrixLin D N) y) = _
    have hMatrix := gradeMapCoefficients_gradeMap_matrix (f) N p y
    change gradeMapCoefficients (f) p (gradeMap D I p (differenceMatrixLin D N) y) =
      gradeMap W I p (differenceMatrixLin W (N.map (f))) (gradeMapCoefficients (f) p y) at hMatrix
    rw [hMatrix]
    rw [show N.map (f) = (M).map (algebraMap K W) from
      polynomialDifferenceWeightedMatrix_specialize K A B a π w]
    exact congrArg _ (gradeMapCoefficients_gradeCoefficientTwist (f) τ ψ
      (polynomialDifferenceSpecialize_semiconj K A B a σ ψA ψB hA) p z)]
  rw [polynomialDifferenceWeightedChain, scalarComplexCoefficientMatrixEnd_f_apply, ← map_smul]
  congr 1
  apply Subtype.ext
  ext i
  simp [gradeMapCoefficients_val, Finsupp.smul_apply, smul_eq_mul]

/-- Coefficient evaluation intertwines the polynomial resolution action
and the native coefficient and coordinate action on the joint fibre. -/
theorem polynomialEvaluationTensorIsoDifference_weighted :
    (Tg) ≫ ((c).hom ≫ (e).hom) = ((c).hom ≫ (e).hom) ≫ (U) := by
  ext p : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  let : Module P (E) := (E).isModule
  let : Module P ((Q).complex.X p) := ((Q).complex.X p).isModule
  change E ⊗[P] (Q).complex.X p at t
  change (e).hom.f p ((Tg).f p t) = (U).f p ((e).hom.f p t)
  refine TensorProduct.inductionOn t ?_ ?_
  · intro x z
    exact polynomialDifferenceWeightedChain_tmul K A B a b σ ψA ψB π w hσ hA hB p x z
  · intro x y hx hy
    simp only [map_add, hx, hy]

end QtSelection.Geometry.Koszul
