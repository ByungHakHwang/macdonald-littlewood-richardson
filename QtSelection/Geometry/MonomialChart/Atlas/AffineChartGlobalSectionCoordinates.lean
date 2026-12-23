import QtSelection.Geometry.Canonical.SchemeModuleEqualOpenCoordinates
import QtSelection.Geometry.MonomialChart.Atlas.AffineChartSectionScalars

/-!
# Native affine module coordinates with the actual ambient section ring
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

set_option hygiene false
local notation "c" => affineSpecOpenCoordinateIso q
local notation "U" => q.opensRange
set_option hygiene true

variable {X : Scheme.{u}} {T : Type u} [CommRing T]
  (q : Spec (CommRingCat.of T) ⟶ X) [IsOpenImmersion q]
  (M : X.Modules) (L : ModuleCat.{u} T)
  (e : (moduleSpecΓFunctor (R := CommRingCat.of T)).obj (M.restrict q) ≅ L)

local notation "R" => Γ(X, U)

/-- A linear identification of the sections on an affine chart becomes
an identification linear over the actual section ring of its open image. -/
def affineModuleGlobalSectionsCoordinateIso :
    M.val.obj (op U) ≅ (ModuleCat.restrictScalars (c).hom.hom).obj L := by
  let A := M.val.obj (op U)
  let f := (c).hom.hom
  let g := (c).inv.hom
  have hfg : RingHom.id (R) = g.comp f := by
    apply RingHom.ext
    intro r
    exact ((c).hom_inv_id_apply r).symm
  exact (ModuleCat.restrictScalarsId'App (RingHom.id (R)) rfl A).symm ≪≫
    ModuleCat.restrictScalarsComp'App f g (RingHom.id (R)) hfg A ≪≫
    (ModuleCat.restrictScalars f).mapIso ((affineModuleGlobalSectionsIso q M).symm ≪≫ e)

/-- The same coordinate isomorphism on any equal presentation of the open. -/
def affineModuleGlobalSectionsCoordinateIsoOnEqualOpen (V : X.Opens) (hV : U = V) :
    M.val.obj (op V) ≅ (ModuleCat.restrictScalars
      (X.presheaf.mapIso (eqToIso hV).op ≪≫ (c)).hom.hom).obj L :=
  schemeModuleSectionIsoOnEqualOpen M hV (c) L (affineModuleGlobalSectionsCoordinateIso q M L e)

/-- The coordinate value is computed by the actual equal-open transport
into the global sections of the affine chart. -/
theorem affineModuleGlobalSectionsCoordinateIsoOnEqualOpen_hom_apply
    (V : X.Opens) (hV : U = V) (x : Γ(M, V)) :
    (affineModuleGlobalSectionsCoordinateIsoOnEqualOpen q M L e V hV).hom x =
      e.hom (M.presheaf.map (eqToHom (q.image_top_eq_opensRange.trans hV)).op x) := by
  change e.hom (M.presheaf.map (eqToHom q.image_top_eq_opensRange).op
    (M.presheaf.map (eqToHom hV).op x)) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  exact congrArg (fun φ ↦ e.hom (M.presheaf.map φ x)) (Subsingleton.elim _ _)

end QtSelection.Geometry.MonomialChart.Atlas
