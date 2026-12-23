import QtSelection.Geometry.MonomialChart.Atlas.AffineChartCoordinateNormalization
import QtSelection.Geometry.MonomialChart.Atlas.AffineChartRegularGenerator
import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyAffineSheafEvaluation

/-!
# Restricting native elements of an affine tautological family
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical QuadraticChart

universe u

set_option quotPrecheck false

variable (S : Type u) [CommRing S] {X : Scheme.{u}}
  (a : X ⟶ Spec (CommRingCat.of S)) {n : ℕ} (f : X ⟶ hilbertScheme S n)
  {R : Type u} [CommRing R] [Algebra S R] (j : Spec (CommRingCat.of R) ⟶ X)
  [IsOpenImmersion j] (hj : j ≫ a = Spec.algebraMap S R)

local notation "Z" => hilbertUniversalFamilyScheme S a f
local notation "p" => hilbertUniversalFamilyToBase S a f
local notation "A" => Plane (R := R) ⧸ (familyOfAffineHilbertPoint S n (j ≫ f)).ideal
local notation "c" => hilbertUniversalFamilyAffineChartInclusion S a f j hj
local notation "g" => Spec.algebraMap R (A)
local notation "b" => hilbertUniversalFamilyAffineSectionIso S a j hj f

private theorem familyAffineGeneratorCoordinate_inv (x : A) :
    (affineSpecOpenCoordinateIso (c)).inv x =
      (Z).presheaf.map (eqToHom (affineFamilyChartInclusion_opensRange S a f j hj)).op ((b).inv x) := by
  let e := affineSpecOpenCoordinateIso (c)
  let h := affineFamilyChartInclusion_opensRange S a f j hj
  have hUse : (Z).presheaf.map (eqToHom h).op ≫ e.hom = (b).hom := by
    unfold hilbertUniversalFamilyAffineChartInclusion
    exact affineSpecOpenCoordinateIso_parametrization _ (b)
  have hi : e.inv = (b).inv ≫ (Z).presheaf.map (eqToHom h).op := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, hUse, Iso.inv_hom_id, Iso.inv_hom_id]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hi) x


/-- A native tautological generator on a subopen is the restriction of the
actual global section of the affine family corresponding to that generator. -/
theorem hilbertTautologicalModuleAffineIso_inv_toOpen_restriction
    (U : (Spec (CommRingCat.of R)).Opens) (x : A) :
    (hilbertTautologicalModuleAffineIso S a f j hj).inv.val.app (op U)
        (tilde.toOpen (ModuleCat.of R A) U x) =
      (Z).presheaf.map (homOfLE ((p).preimage_mono (j.image_le_opensRange U))).op ((b).inv x) := by
  let C := (g) ⁻¹ᵁ U
  let h := Cohomology.openSquare_image_preimage_eq (p) (g) j (c)
    (hilbertUniversalFamilyAffineChartInclusion_comp S a f j hj)
    (affineFamilyChartInclusion_opensRange S a f j hj) U
  let r := (eqToHom (affineFamilyChartInclusion_opensRange S a f j hj)).op
  let s := (homOfLE ((c).image_le_opensRange C)).op
  let t := (eqToHom h.symm).op
  let v := (homOfLE ((p).preimage_mono (j.image_le_opensRange U))).op
  let z := (b).inv x
  have h₁ := hilbertTautologicalModuleAffineIso_inv_toOpen S a f j hj U x
  have h₂ : ((c).appIso C).inv (tilde.toOpen (ModuleCat.of A A) C x) =
      (Z).presheaf.map s ((Z).presheaf.map r z) :=
    (affineSpecOpenCoordinateIso_inv_restrict_regularGenerator (c) C x).trans
      (congrArg ((Z).presheaf.map s) (familyAffineGeneratorCoordinate_inv S a f j hj x))
  have h₃ : (Z).presheaf.map t ((Z).presheaf.map s ((Z).presheaf.map r z)) =
      (Z).presheaf.map v z := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact congrArg (fun a ↦ (Z).presheaf.map a z) (Subsingleton.elim _ _)
  exact h₁.trans ((congrArg ((Z).presheaf.map t) h₂).trans h₃)

end QtSelection.Geometry.MonomialChart.Atlas
