import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyAffineSheaf

/-!
# Evaluation of the affine tautological chart comparison
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Cohomology QuadraticChart

universe u

set_option quotPrecheck false

set_option hygiene false
local notation "Z" => hilbertUniversalFamilyScheme S a f
local notation "p" => hilbertUniversalFamilyToBase S a f
local notation "A" => Plane (R := R) ⧸ (familyOfAffineHilbertPoint S n ((j) ≫ (f))).ideal
local notation "g" => Spec.algebraMap R (A)
local notation "c" => hilbertUniversalFamilyAffineChartInclusion S a f j hj
local notation "Q" => SheafOfModules.unit (Z).ringCatSheaf
local notation "eqOpen[" U "]" => openSquare_image_preimage_eq (p) (g) (j) (c)
  (hilbertUniversalFamilyAffineChartInclusion_comp S a f j hj)
  (affineFamilyChartInclusion_opensRange S a f j hj) (U)
set_option hygiene true

variable (S : Type u) [CommRing S] {X : Scheme.{u}}
  (a : X ⟶ Spec (CommRingCat.of S)) {n : ℕ} (f : X ⟶ hilbertScheme S n)
  {R : Type u} [CommRing R] [Algebra S R]
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j] (hj : j ≫ a = Spec.algebraMap S R)

private abbrev familySquare := pushforwardRestrictIsoOfOpenSquare (p) (g) j (c)
  (hilbertUniversalFamilyAffineChartInclusion_comp S a f j hj)
  (affineFamilyChartInclusion_opensRange S a f j hj)

/-- The affine tautological chart comparison sends the local representative
of an element of the family algebra to that regular function on the actual
preimage open. -/
theorem hilbertTautologicalModuleAffineIso_inv_toOpen
    (U : (Spec (CommRingCat.of R)).Opens) (x : A) :
    (hilbertTautologicalModuleAffineIso S a f j hj).inv.val.app (op U)
      (tilde.toOpen (ModuleCat.of R A) U x) =
    (Z).presheaf.map (eqToHom (eqOpen[U]).symm).op (((c).appIso ((g) ⁻¹ᵁ U)).inv
      (tilde.toOpen (ModuleCat.of A A) ((g) ⁻¹ᵁ U) x)) := by
  let e := (familySquare S a f j hj).app (Q)
  let w := tilde.toOpen (ModuleCat.of R A) U x
  let y := ((c).appIso ((g) ⁻¹ᵁ U)).inv (tilde.toOpen (ModuleCat.of A A) ((g) ⁻¹ᵁ U) x)
  let z := (Z).presheaf.map (eqToHom (eqOpen[U]).symm).op y
  have hz : e.hom.val.app (op U) z = y := by
    have he := pushforwardRestrictIsoOfOpenSquare_hom_app_app (p) (g) j (c)
      (hilbertUniversalFamilyAffineChartInclusion_comp S a f j hj)
      (affineFamilyChartInclusion_opensRange S a f j hj) (Q) U z
    change e.hom.val.app (op U) z = (Z).presheaf.map (eqToHom (eqOpen[U])).op z at he
    have hc : (eqToHom (eqOpen[U]).symm).op ≫ (eqToHom (eqOpen[U])).op = 𝟙 _ :=
      Subsingleton.elim _ _
    rw [he]
    change (Z).presheaf.map (eqToHom (eqOpen[U])).op
      ((Z).presheaf.map (eqToHom (eqOpen[U]).symm).op y) = y
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hc]
    exact congr($((Z).presheaf.map_id (op ((c) ''ᵁ ((g) ⁻¹ᵁ U)))) y)
  have hw : (hilbertTautologicalModuleAffineIso S a f j hj).inv.val.app (op U) w =
      e.inv.val.app (op U) y := by
    change e.inv.val.app (op U) (((c).appIso ((g) ⁻¹ᵁ U)).inv
      ((affinePushforwardUnitIsoTilde R A).inv.val.app (op U) w)) = _
    rw [affinePushforwardUnitIsoTilde_inv_toOpen]
  have hi := congrArg (e.inv.val.app (op U)) hz
  exact hw.trans (hi.symm.trans (congr($(e.hom_inv_id).val.app (op U) z)))

end QtSelection.Geometry.MonomialChart.Atlas
