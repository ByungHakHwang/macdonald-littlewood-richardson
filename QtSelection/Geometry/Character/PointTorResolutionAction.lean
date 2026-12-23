import QtSelection.Geometry.Character.PointTorWeightedAction

/-!
# Semilinear point Tor via an equivariant resolution
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

set_option backward.isDefEq.respectTransparency false

universe u

namespace QtSelection.Geometry.Koszul

variable {R : Type u} [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
variable (σ : R ≃+* R) (hσ : ∀ r, algebraMap R A (σ r) = algebraMap R A r)

private abbrev PointTorModuleCategory (R : Type u) [CommRing R] := ModuleCat.{u} R
local notation "C" => PointTorModuleCategory R
local notation "point" => ModuleCat.of R A
local notation "twist" => ModuleCat.restrictScalars σ.toRingHom
local notation "shape" => ComplexShape.down ℕ
local notation "G" => Functor.mapHomologicalComplex (tensorLeft point) shape

variable {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
variable (g : M ⟶ (ModuleCat.restrictScalars σ.toRingHom).obj M)
variable (φ : P.complex ⟶
  ((ModuleCat.restrictScalars σ.toRingHom).mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex)

/-- Tensor a semilinear lift to a resolution with the fixed point. -/
def pointTensorResolutionAction : (G).obj P.complex ⟶ (G).obj P.complex := by
  let τ := pointTensorComplexTwistIso A σ hσ P.complex
  exact (G).map φ ≫ τ.hom

/-- A semilinear action on point Tor is computed by any lift of that
action to a projective resolution. -/
@[reassoc]
theorem pointTorSemilinearAction_eq_homologyMap
    (hφ : φ.f 0 ≫ (twist).map (P.π.f 0) = P.π.f 0 ≫ g) (d : ℕ) :
    pointTorSemilinearAction A σ hσ g d ≫ (P.isoLeftDerivedObj (tensorLeft point) d).hom =
      (P.isoLeftDerivedObj (tensorLeft point) d).hom ≫
        HomologicalComplex.homologyMap (pointTensorResolutionAction A σ hσ P φ) d := by
  let P' := (twist).mapProjectiveResolution P
  let F := tensorLeft point
  let H := HomologicalComplex.homologyFunctor C shape d
  let τ := pointTensorComplexTwistIso A σ hσ P.complex
  have hLift : φ.f 0 ≫ P'.π.f 0 = P.π.f 0 ≫ g := by
    rw [pointTwistProjectiveResolution_π_f_zero]
    exact hφ
  change (((F.leftDerived d).map g ≫ (torPointTwistNatIso A σ hσ d).hom.app M) ≫
      (P.isoLeftDerivedObj F d).hom) =
    (P.isoLeftDerivedObj F d).hom ≫ H.map ((G).map φ ≫ τ.hom)
  rw [Category.assoc, torPointTwistNatIso_hom_app_eq A σ hσ P d,
    ProjectiveResolution.isoLeftDerivedObj_hom_naturality_assoc g P P' φ hLift F d]
  change (P.isoLeftDerivedObj F d).hom ≫ H.map ((G).map φ) ≫ H.map τ.hom =
    (P.isoLeftDerivedObj F d).hom ≫ H.map ((G).map φ ≫ τ.hom)
  rw [← H.map_comp]

end QtSelection.Geometry.Koszul
