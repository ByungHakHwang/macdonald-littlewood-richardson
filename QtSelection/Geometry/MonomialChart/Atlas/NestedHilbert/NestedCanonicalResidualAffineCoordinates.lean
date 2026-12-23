import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.NestedCanonicalResidualAffineGenerators

/-!
# Actual canonical sections read in the native residual dual
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical

universe u

set_option quotPrecheck false

variable (S T : Type u) [CommRing S] [CommRing T] [Algebra S T] {n : ℕ}
  (q : Spec (CommRingCat.of T) ⟶ nestedHilbertScheme S n (n + 1)) [IsOpenImmersion q]
  (hq : q ≫ nestedHilbertToBase S n (n + 1) = Spec.algebraMap S T)

local notation "π" => nestedHilbertToBase S n (n + 1)
local notation "ω" => nestedHilbertCanonicalSheaf S n
local notation "d" => 2 * (n + 1)
local notation "H" => nestedChartResidualModuleAt S T q
local notation "A" => ModuleCat.of T (Dual T (H))
local notation "R" => Γ(nestedHilbertScheme S n (n + 1), q.opensRange)
local notation "c" => affineSpecOpenCoordinateIso q

/-- The residual dual is an affine coordinate model for the actual
canonical section module. -/
def nestedCanonicalResidualAffineSectionCoordinates
    (E : (⋀[T]^(d) (KaehlerDifferential S T)) ≃ₗ[T] Dual T (H)) :
    (ModuleCat.restrictScalars (c).inv.hom).obj ((ω).val.obj (op q.opensRange)) ≅ A :=
  (affineChartExteriorSectionsIso S (π) q hq (d)).symm ≪≫
    affineNativeExteriorObjIso S T (d) ≪≫ E.toModuleIso

/-- Read canonical sections as residual functionals, keeping the
actual section ring of the affine open as base ring. -/
def nestedCanonicalResidualAffineSectionIso
    (E : (⋀[T]^(d) (KaehlerDifferential S T)) ≃ₗ[T] Dual T (H)) :
    (ω).val.obj (op q.opensRange) ≅ (ModuleCat.restrictScalars (c).hom.hom).obj (A) := by
  let M := (ω).val.obj (op q.opensRange)
  let f := (c).hom.hom
  let g := (c).inv.hom
  let e := nestedCanonicalResidualAffineSectionCoordinates S T q hq E
  have hfg : RingHom.id (R) = g.comp f := by
    apply RingHom.ext
    intro r
    exact ((c).hom_inv_id_apply r).symm
  exact (ModuleCat.restrictScalarsId'App (RingHom.id (R)) rfl M).symm ≪≫
    ModuleCat.restrictScalarsComp'App f g (RingHom.id (R)) hfg M ≪≫
    (ModuleCat.restrictScalars f).mapIso e

end QtSelection.Geometry.MonomialChart.Atlas
