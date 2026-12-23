import QtSelection.Geometry.Character.KoszulPointTorAction
import QtSelection.Geometry.Character.KoszulScalarResolution
import QtSelection.Geometry.Character.PointTorResolutionAction

/-!
# Koszul semilinearity over the base of the coefficient algebra
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory RingTheory.Sequence

universe u

namespace QtSelection.Geometry.Koszul


variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
variable (σ : R ≃+* R) (τ : B ≃+* B)
variable (h : τ.toRingHom.comp (algebraMap R B) = (algebraMap R B).comp σ.toRingHom)

local notation "res" => ModuleCat.restrictScalars (algebraMap R B)
local notation "resR" => ModuleCat.restrictScalars σ.toRingHom
local notation "resB" => ModuleCat.restrictScalars τ.toRingHom
local notation "shape" => ComplexShape.down ℕ
local notation "I(" a ")" => Ideal.span (Set.range (finEquations a))

/-- Restriction of scalars is compatible with a commuting square of ring
maps. This comparison is the identity on elements. -/
def scalarRestrictionTwistIso :
    resB ⋙ res ≅ res ⋙ resR :=
  (ModuleCat.restrictScalarsComp (algebraMap R B) τ.toRingHom).symm ≪≫
    ModuleCat.restrictScalarsComp' σ.toRingHom (algebraMap R B) _ h

@[simp]
theorem scalarRestrictionTwistIso_hom_app_apply (M : ModuleCat.{u} B) (x : M) :
    (scalarRestrictionTwistIso σ τ h).hom.app M x = x :=
  rfl

variable {n : ℕ} (a : Fin n → B)
variable (f : (KoszulFin.{u} n → B) →ₗ[B] (KoszulFin.{u} n → B))
variable (hf : (coordinateCovector (finEquations a)).comp f =
  coordinateCovector (finEquations (τ ∘ a)))
variable (hi : Ideal.span (Set.range (finEquations (τ ∘ a))) ≤
  Ideal.span (Set.range (finEquations a)))

/-- The native semilinear quotient operator viewed over the base. -/
def scalarEquationQuotientAutomorphism :
    restrictedQuotient R a ⟶ (resR).obj (restrictedQuotient R a) :=
  (res).map (equationQuotientAutomorphism τ a hi) ≫
    (scalarRestrictionTwistIso σ τ h).hom.app (ModuleCat.of B (B ⧸ I(a)))

@[simp]
theorem scalarEquationQuotientAutomorphism_mk (x : B) :
    scalarEquationQuotientAutomorphism σ τ h a hi (Ideal.Quotient.mk I(a) x) =
      Ideal.Quotient.mk I(a) (τ x) :=
  rfl

/-- A compatible coefficient map and equation matrix lift the actual
semilinear quotient operator to its Koszul complex over the base. -/
def scalarComplexAutomorphism :
    scalarComplex R a ⟶ ((resR).mapHomologicalComplex shape).obj (scalarComplex R a) :=
  ((res).mapHomologicalComplex shape).map (complexAutomorphism τ a f hf) ≫
    (NatTrans.mapHomologicalComplex (scalarRestrictionTwistIso σ τ h).hom shape).app
      (complex (finEquations a))

/-- The semilinear lift commutes with the genuine Koszul augmentation. -/
theorem scalarComplexAutomorphism_augmentation :
    (scalarComplexAutomorphism σ τ h a f hf).f 0 ≫
        (resR).map ((scalarAugmentationChainMap R a).f 0) =
      (scalarAugmentationChainMap R a).f 0 ≫ scalarEquationQuotientAutomorphism σ τ h a hi := by
  rw [scalarAugmentationChainMap_f_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp
    (complexAutomorphism_augmentation τ a f hf hi)) z

variable (K : Type u) [CommRing K] [Algebra R K]
variable (hσ : ∀ r, algebraMap R K (σ r) = algebraMap R K r)

end QtSelection.Geometry.Koszul
