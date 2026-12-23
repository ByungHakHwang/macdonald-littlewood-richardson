import QtSelection.Geometry.Canonical.AffineStructureSectionModuleCoordinates
import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyAffine

/-!
# Structure direct-image coordinates from an affine open square
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

set_option hygiene false
local notation "P" => (Scheme.Modules.pushforward p).obj (SheafOfModules.unit Y.ringCatSheaf)
local notation "ρ" => X.presheaf.mapIso (eqToIso hV).op ≪≫ affineSpecOpenCoordinateIso q
local notation "σ" => Y.presheaf.mapIso (eqToIso hY).op ≪≫ affineSpecOpenCoordinateIso d
set_option hygiene true

variable {X Y : Scheme.{u}} (p : Y ⟶ X)
  {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (q : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion q]
  (d : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion d]
  (h : d ≫ p = Spec.algebraMap R A ≫ q)
  (V : X.Opens) (hV : q.opensRange = V) (hY : d.opensRange = p ⁻¹ᵁ V)

include h in
private theorem affineStructurePushforwardScalarSquare :
    ((σ).commRingCatIsoToRingEquiv.toRingHom).comp (p.app V).hom =
      (algebraMap R A).comp (ρ).hom.hom := by
  subst V
  let b := CommRingCat.ofHom (algebraMap R A)
  let s := (homOfLE (le_of_eq hY)).op
  let t := (eqToHom hY).op
  have hst : s = t := Subsingleton.elim _ _
  have he := affineSpecOpenCoordinateIso_comp q d p b h (le_of_eq hY)
  change (p.app q.opensRange ≫ Y.presheaf.map s) ≫ (affineSpecOpenCoordinateIso d).hom =
    (affineSpecOpenCoordinateIso q).hom ≫ b at he
  rw [hst, Category.assoc] at he
  apply RingHom.ext
  intro r
  change (p.app q.opensRange ≫ Y.presheaf.map t ≫ (affineSpecOpenCoordinateIso d).hom) r =
    b ((affineSpecOpenCoordinateIso q).hom (X.presheaf.map (eqToHom (rfl : q.opensRange = q.opensRange)).op r))
  have hId : (eqToHom (rfl : q.opensRange = q.opensRange)).op = 𝟙 (op q.opensRange) := Subsingleton.elim _ _
  rw [hId, X.presheaf.map_id]
  exact congrArg (fun f : Γ(X, q.opensRange) ⟶ CommRingCat.of A ↦ f r) he

/-- The ring coordinates on the upper affine open are linear over the
actual structure ring of the lower open. -/
def affineStructurePushforwardSectionCoordinateIso :
    (P).val.obj (op V) ≅ (ModuleCat.restrictScalars (ρ).hom.hom).obj (ModuleCat.of R A) :=
  schemeModuleStructurePushforwardSectionIso p V ≪≫
    moduleCatRegularScalarIso (p.app V).hom (ρ).hom.hom (σ).commRingCatIsoToRingEquiv
      (affineStructurePushforwardScalarSquare p q d h V hV hY)

/-- The underlying coordinate function is the upper affine ring map. -/
theorem affineStructurePushforwardSectionCoordinateIso_hom_apply (x : Γ(P, V)) :
    (affineStructurePushforwardSectionCoordinateIso p q d h V hV hY).hom x = (σ).hom x := rfl

end QtSelection.Geometry.MonomialChart.Atlas
