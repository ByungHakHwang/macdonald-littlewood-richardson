import QtSelection.Geometry.Canonical.ExteriorAffineChartGenerators
import QtSelection.Geometry.MonomialChart.Atlas.TautologicalDeterminantSheaf
import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyAffineSheafEvaluation

/-!
# Exterior generators for the actual affine tautological family
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical QuadraticChart

universe u

set_option quotPrecheck false

variable (S : Type u) [CommRing S] {X : Scheme.{u}}
  (a : X ⟶ Spec (CommRingCat.of S)) {n : ℕ} (f : X ⟶ hilbertScheme S n)
  {R : Type u} [CommRing R] [Algebra S R] (j : Spec (CommRingCat.of R) ⟶ X)
  [IsOpenImmersion j] (hj : j ≫ a = Spec.algebraMap S R)

local notation "A" => ModuleCat.of R (Plane (R := R) ⧸ (familyOfAffineHilbertPoint S n (j ≫ f)).ideal)
local notation "B" => (A).exteriorPower n
local notation "Y" => Spec (CommRingCat.of R)
local notation "M" => hilbertTautologicalModule S a f
local notation "e" => hilbertTautologicalModuleAffineIso S a f j hj

/-- The actual exterior power of the tautological module restricts to
the associated exterior power of the affine family algebra. -/
def hilbertTautologicalExteriorChartIso :
    (schemeModuleExterior (M) n).restrict j ≅ tilde (B) :=
  schemeModuleExteriorAffineChartIso j (M) (A) (e) n

/-- A simple wedge of elements in the affine family algebra corresponds
to the wedge of the actual tautological sections they represent. -/
theorem hilbertTautologicalExteriorChartIso_inv_toOpen_mk (U : (Y).Opens) (v : Fin n → A) :
    (hilbertTautologicalExteriorChartIso S a f j hj).inv.val.app (op U)
      (tilde.toOpen (B) U (ModuleCat.exteriorPower.mk v)) =
    affineChartExteriorWedgeSection (M) (j ''ᵁ U) n
      (fun i ↦ (e).inv.val.app (op U) (tilde.toOpen (A) U (v i))) :=
  schemeModuleExteriorAffineChartIso_inv_toOpen_mk j (M) (A) (e) n U v

end QtSelection.Geometry.MonomialChart.Atlas
