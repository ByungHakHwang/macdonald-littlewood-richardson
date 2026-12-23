import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualAffineLinear
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.CanonicalSheaf
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.Zero
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualProjection
import QtSelection.Geometry.Canonical.RelativeExteriorAffine
import QtSelection.Algebra.SplitDeterminantLine

/-!
# The canonical and residual lines for the flag of lengths zero and one
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart QtSelection.Algebra

universe u

variable (S : Type u) [CommRing S]

local notation "A" => Plane (R := S)
local notation "N" => nestedHilbertScheme S 0 1
local notation "p" => nestedHilbertToBase S 0 1

private def planeVariables : PlaneVar ≃ Fin 2 where
  toFun
    | .x => 0
    | .y => 1
  invFun i := if i = 0 then .x else .y
  left_inv i := by cases i <;> rfl
  right_inv i := by
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl <;> rfl

private def zeroOnePlaneIso : Spec (CommRingCat.of (A)) ≅ N :=
  ((nestedHilbertZeroLeftIso S 1) ≪≫ ferrersSchemeLengthOneIsoPlane S).symm

local notation "j" => Iso.hom (zeroOnePlaneIso S)
local notation "iN" => nestedHilbertInclusion S 0 1
local notation "f" => iN ≫ pullback.fst (hilbertToBase S 0) (hilbertToBase S 1)
local notation "g" => iN ≫ pullback.snd (hilbertToBase S 0) (hilbertToBase S 1)

private theorem zeroOnePlaneIso_overBase : (j) ≫ (p) = Spec.algebraMap S (A) := by
  have h : (zeroOnePlaneIso S).inv ≫ Spec.algebraMap S (A) = p := by
    change (nestedHilbertZeroLeftIso S 1).hom ≫
      (ferrersSchemeLengthOneIsoPlane S).hom ≫ Spec.algebraMap S (A) = _
    rw [ferrersSchemeLengthOneIsoPlane_overBase, nestedHilbertToBase_eq_second]
    rfl
  rw [← h, Iso.hom_inv_id_assoc]

private def unrestrictAlongIso {X Y : Scheme.{u}} (e : X ≅ Y) (M : Y.Modules)
    (trivial : M.restrict e.hom ≅ SheafOfModules.unit X.ringCatSheaf) :
    M ≅ SheafOfModules.unit Y.ringCatSheaf := by
  let F := Scheme.Modules.restrictFunctor e.inv
  let h := Scheme.Modules.restrictFunctorCongr e.inv_hom_id
  exact (Scheme.Modules.restrictFunctorId.app M).symm ≪≫ (h.app M).symm ≪≫
    (Scheme.Modules.restrictFunctorComp e.inv e.hom).app M ≪≫
    F.mapIso trivial ≪≫ Scheme.Modules.restrictUnitIso e.inv

/-- The actual relative canonical sheaf for the length-zero and length-one
incidence is trivial. Its generator on the plane is the wedge of the two
coordinate differentials. -/
def nestedCanonicalZeroOneTrivialIso :
    nestedHilbertCanonicalSheaf S 0 ≅ SheafOfModules.unit (N).ringCatSheaf := by
  let b := (KaehlerDifferential.mvPolynomialBasis S PlaneVar).reindex planeVariables
  let M := ⋀[(A)]^2 (KaehlerDifferential S (A))
  let te : M ≃ₗ[(A)] (A) := (topExteriorBasis b).equiv (Basis.singleton Unit (A)) (Equiv.refl Unit)
  apply unrestrictAlongIso (zeroOnePlaneIso S)
  exact Canonical.relativeExteriorCotangentChartIsoTilde S (p) (CommRingCat.of (A))
    (j) (zeroOnePlaneIso_overBase S) 2 ≪≫
    (tilde.functor (CommRingCat.of (A))).mapIso te.toModuleIso ≪≫ tildeSelf

private def zeroOneResidualKernelEquiv {R : Type u} [CommRing R]
    (F : AffineFamily PlaneVar R 0) (G : AffineFamily PlaneVar R 1) (h : G.ideal ≤ F.ideal) :
    AffineFamily.containmentKernel F G h ≃ₗ[R] R := by
  let Q := Plane (R := R) ⧸ G.ideal
  have hF : Subsingleton (Plane (R := R) ⧸ F.ideal) :=
    Ideal.Quotient.subsingleton_iff.mpr (AffineFamily.ideal_eq_top_of_length_zero F)
  have hker : AffineFamily.containmentKernel F G h = (⊤ : Submodule R Q) := by
    apply LinearMap.ker_eq_top.mpr
    exact LinearMap.ext (fun x ↦ hF.elim _ _)
  have hQ : Module.rankAtStalk (R := R) Q = 1 := funext G.rankAtStalk_eq
  let e := AlgEquiv.ofBijective (Algebra.ofId R Q) (Module.algebraMap_bijective_of_rankAtStalk hQ)
  exact (LinearEquiv.ofEq _ _ hker).trans (Submodule.topEquiv.trans e.toLinearEquiv.symm)

/-- The residual sheaf of the actual flag of lengths zero and one is the
structure sheaf. -/
def nestedResidualZeroOneTrivialIso :
    nestedResidualSheaf S 0 ≅ SheafOfModules.unit (N).ringCatSheaf := by
  let F := familyOfAffineHilbertPoint S 0 ((j) ≫ (f))
  let G := familyOfAffineHilbertPoint S 1 ((j) ≫ (g))
  let h := hilbertUniversalFamilyAffineContainment_le S (p) (f) (g)
    (nestedSecondUniversalIdeal_le_first S 0) (j) (zeroOnePlaneIso_overBase S)
  apply unrestrictAlongIso (zeroOnePlaneIso S)
  exact nestedResidualAffineTildeIso S 0 (j) (zeroOnePlaneIso_overBase S) ≪≫
    (tilde.functor (CommRingCat.of (A))).mapIso
      (zeroOneResidualKernelEquiv F G h).toModuleIso ≪≫ tildeSelf

end QtSelection.Geometry.MonomialChart.Atlas
