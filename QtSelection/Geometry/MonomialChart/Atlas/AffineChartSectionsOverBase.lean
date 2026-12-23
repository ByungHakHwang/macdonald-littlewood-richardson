import QtSelection.Geometry.Canonical.RelativeCotangent
import QtSelection.Geometry.MonomialChart.Atlas.AffineChartSectionScalars

/-!
# Coordinates of affine section algebras over the structural base
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "U" => j.opensRange
local notation "Y" => Spec (CommRingCat.of R)
set_option hygiene true

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K))
  {R : Type u} [CommRing R] [Algebra K R] (j : Spec (CommRingCat.of R) ⟶ X)
  [IsOpenImmersion j] (h : j ≫ p = Spec.algebraMap K R)

include h in
/-- The affine coordinate comparison is a map of algebras over the
structural base of the scheme. -/
theorem affineSpecOpenCoordinateIso_hom_affineBaseSections :
    ((affineBaseSections K p).app (op U)) ≫ (affineSpecOpenCoordinateIso j).hom =
      CommRingCat.ofHom (algebraMap K R) := by
  have hU : (⊤ : (Y).Opens) ≤ j ⁻¹ᵁ U := by simp
  have ha := affineSpecOpenCoordinateIso_eq_appLE_top j
  change j.appLE U (⊤ : (Y).Opens) hU ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom = _ at ha
  rw [← ha]
  change (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appTop ≫ X.presheaf.map (U).leTop.op ≫
      j.appLE U (⊤ : (Y).Opens) hU ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom = _
  rw [Scheme.Hom.map_appLE_assoc]
  change (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appTop ≫ j.appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom = _
  rw [← Scheme.Hom.comp_appTop_assoc, h, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

end QtSelection.Geometry.MonomialChart.Atlas
