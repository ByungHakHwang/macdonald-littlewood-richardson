import QtSelection.Geometry.Canonical.AffineDualPushforward
import QtSelection.Geometry.Cohomology.OpenImmersionPushforwardBaseChange
import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyResidual
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# The tautological sheaf on an affine chart of a Hilbert family
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Cohomology QuadraticChart

universe u

set_option quotPrecheck false

variable (S : Type u) [CommRing S] {X : Scheme.{u}}
  (a : X ⟶ Spec (CommRingCat.of S)) {n : ℕ} (f : X ⟶ hilbertScheme S n)
  {R : Type u} [CommRing R] [Algebra S R]
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j] (hj : j ≫ a = Spec.algebraMap S R)

local notation "Z" => hilbertUniversalFamilyScheme S a f
local notation "p" => hilbertUniversalFamilyToBase S a f
local notation "W" => p ⁻¹ᵁ j.opensRange
local notation "Family" => familyOfAffineHilbertPoint S n (j ≫ f)
local notation "A" => Plane (R := R) ⧸ (Family).ideal
local notation "g" => Spec.algebraMap R A
local notation "e" => hilbertUniversalFamilyAffineSectionIso S a j hj f

include hj in
private theorem affineFamilyChartIsAffine : IsAffineOpen W := by
  rw [hilbertUniversalFamilyAffine_preimage S a j hj f]
  exact IsAffineOpen.preimage (isAffineOpen_opensRange (hilbertPlaneAffineChart S a j hj))
    (hilbertUniversalFamilyIdeal S a f).subschemeι

local notation "hW" => affineFamilyChartIsAffine S a f j hj

/-- The affine scheme of the classified family identifies with the open
of the actual universal family above the affine chart. -/
def hilbertUniversalFamilyAffineChartInclusion : Spec (CommRingCat.of A) ⟶ Z :=
  Spec.map (e).hom ≫ (hW).fromSpec

local notation "c" => hilbertUniversalFamilyAffineChartInclusion S a f j hj

instance hilbertUniversalFamilyAffineChartInclusion_isOpenImmersion : IsOpenImmersion c := by
  unfold hilbertUniversalFamilyAffineChartInclusion
  infer_instance

theorem affineFamilyChartInclusion_opensRange : (c).opensRange = W := by
  unfold hilbertUniversalFamilyAffineChartInclusion
  rw [Scheme.Hom.opensRange_comp_of_isIso, IsAffineOpen.opensRange_fromSpec]

@[reassoc]
theorem hilbertUniversalFamilyAffineChartInclusion_comp :
    c ≫ p = g ≫ j := by
  let hU := isAffineOpen_opensRange j
  have heq := IsAffineOpen.SpecMap_appLE_fromSpec p hU (hW) (le_rfl : W ≤ W)
  rw [hilbertUniversalFamilyAffineChartInclusion, Category.assoc, ← heq, ← Category.assoc,
    ← Spec.map_comp]
  have hp : (p).appLE j.opensRange W le_rfl = (p).app j.opensRange :=
    (Scheme.Hom.app_eq_appLE _).symm
  rw [hp, hilbertUniversalFamilyAffineSectionIso_base S a j hj f, Spec.map_comp, Category.assoc]
  exact congrArg (g ≫ ·) (affineSpecOpenCoordinateIso_Spec_map j)

/-- On the actual affine chart, the tautological sheaf is associated
to the coordinate module of the classified finite family. -/
def hilbertTautologicalModuleAffineIso :
    (hilbertTautologicalModule S a f).restrict j ≅ tilde (ModuleCat.of R A) :=
  (pushforwardRestrictIsoOfOpenSquare p g j c
    (hilbertUniversalFamilyAffineChartInclusion_comp S a f j hj)
    (affineFamilyChartInclusion_opensRange S a f j hj)).app (SheafOfModules.unit (Z).ringCatSheaf) ≪≫
    (Scheme.Modules.pushforward g).mapIso (Scheme.Modules.restrictUnitIso c) ≪≫
    affinePushforwardUnitIsoTilde R A

end QtSelection.Geometry.MonomialChart.Atlas
