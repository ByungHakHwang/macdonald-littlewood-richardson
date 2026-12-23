import QtSelection.Geometry.Canonical.RelativeExteriorAffineSections
import QtSelection.Geometry.MonomialChart.Atlas.AffineChartSectionsOverBase

/-!
# Native exterior coordinates on an actual affine chart's sections
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

set_option hygiene false
local notation "U" => j.opensRange
local notation "A" => CommRingCat.ofHom (algebraMap K R)
local notation "B" => (affineBaseSections K p).app (op U)
local notation "e" => affineSpecOpenCoordinateIso j
local notation "P" => relativeExteriorCotangentPresheaf K p n
local notation "M" => relativeExteriorCotangentSheaf K p n
local notation "Ω₀" => CommRingCat.KaehlerDifferential (A)
local notation "Ω₁" => (relativeCotangentPresheaf K p).obj (op U)
set_option hygiene true

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K))
  {R : Type u} [CommRing R] [Algebra K R] (j : Spec (CommRingCat.of R) ⟶ X)
  [IsOpenImmersion j] (h : j ≫ p = Spec.algebraMap K R) (n : ℕ)

include h in
private theorem nativeChartExteriorSquare : 𝟙 (CommRingCat.of K) ≫ B = A ≫ (e).inv := by
  rw [Category.id_comp, ← affineSpecOpenCoordinateIso_hom_affineBaseSections K p j h,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

private def nativeChartExteriorToPresheaf : (Ω₀).exteriorPower n ⟶
    (ModuleCat.restrictScalars (e).inv.hom).obj ((P).obj (op U)) :=
  exteriorModuleRestrict (e).inv
    (CommRingCat.KaehlerDifferential.map (nativeChartExteriorSquare K p j h)) n

private theorem nativeChartExteriorToPresheaf_bijective :
    Function.Bijective (nativeChartExteriorToPresheaf K p j h n).hom :=
  exteriorModuleRestrict_bijective_of_ringIso (e).inv
    (CommRingCat.KaehlerDifferential.map (nativeChartExteriorSquare K p j h)) n
    (ConcreteCategory.bijective_of_isIso (e).inv)
    (kaehlerMap_bijective_of_iso (A) (B) (e).symm (nativeChartExteriorSquare K p j h))

/-- The native exterior module of the affine coordinates identifies with
the actual sections of the exterior cotangent sheaf on the image. -/
def affineChartExteriorSectionsIso : (Ω₀).exteriorPower n ≅
    (ModuleCat.restrictScalars (e).inv.hom).obj ((M).val.obj (op U)) :=
  (LinearEquiv.ofBijective (nativeChartExteriorToPresheaf K p j h n).hom
    (nativeChartExteriorToPresheaf_bijective K p j h n)).toModuleIso ≪≫
    (ModuleCat.restrictScalars (e).inv.hom).mapIso
      (relativeExteriorCotangentSectionsEquiv K p n (isAffineOpen_opensRange j)).toModuleIso

/-- Under the native section comparison, a wedge of chart differentials
is the sheafification of the corresponding wedge of actual sections. -/
theorem affineChartExteriorSectionsIso_hom_mk_d (c : Fin n → R) :
    (affineChartExteriorSectionsIso K p j h n).hom
      (ModuleCat.exteriorPower.mk (R := R) («M» := Ω₀) (n := n)
        (fun k ↦ CommRingCat.KaehlerDifferential.d (f := A) (c k))) =
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (P).presheaf).app (op U)
      (ModuleCat.exteriorPower.mk (R := Γ(X, U)) («M» := Ω₁) (n := n)
        (fun k ↦ CommRingCat.KaehlerDifferential.d (f := B) ((e).inv (c k)))) := by
  let m := CommRingCat.KaehlerDifferential.map (nativeChartExteriorSquare K p j h)
  let v : Fin n → Ω₀ := fun k ↦ CommRingCat.KaehlerDifferential.d (c k)
  let η := CategoryTheory.toSheafify (Opens.grothendieckTopology X) (P).presheaf
  change (η.app (op U)) (exteriorModuleRestrict (e).inv m n (ModuleCat.exteriorPower.mk v)) = _
  rw [exteriorModuleRestrict_mk]
  have hd (k : Fin n) : m (v k) = CommRingCat.KaehlerDifferential.d (f := B) ((e).inv (c k)) :=
    CommRingCat.KaehlerDifferential.map_d (nativeChartExteriorSquare K p j h) (c k)
  exact congrArg (fun t : Fin n → Ω₁ ↦ η.app (op U)
    (ModuleCat.exteriorPower.mk (R := Γ(X, U)) («M» := Ω₁) (n := n) t)) (funext hd)

end QtSelection.Geometry.MonomialChart.Atlas
