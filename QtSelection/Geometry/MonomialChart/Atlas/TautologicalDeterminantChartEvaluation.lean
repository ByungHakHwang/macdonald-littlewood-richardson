import QtSelection.Geometry.Canonical.DualAffineChartGenerators
import QtSelection.Geometry.MonomialChart.Atlas.TautologicalExteriorChartEvaluation

/-!
# The actual determinant dual evaluates the native affine determinants
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical QuadraticChart

universe u

set_option quotPrecheck false

local notation "O[" V "]" => SheafOfModules.unit (V).ringCatSheaf

set_option hygiene false
local notation "A" => Plane (R := R) ⧸ (familyOfAffineHilbertPoint S n (j ≫ f)).ideal
local notation "B" => (ModuleCat.of R (A)).exteriorPower n
local notation "Y" => Spec (CommRingCat.of R)
local notation "E" => schemeModuleExterior (hilbertTautologicalModule S a f) n
local notation "Φ" => hilbertFamilyDeterminantDualSheafAffineIso S a f j hj
set_option hygiene true

variable (S : Type u) [CommRing S] {X : Scheme.{u}}
  (a : X ⟶ Spec (CommRingCat.of S)) {n : ℕ} (f : X ⟶ hilbertScheme S n)
  {R : Type u} [CommRing R] [Algebra S R] (j : Spec (CommRingCat.of R) ⟶ X)
  [IsOpenImmersion j] (hj : j ≫ a = Spec.algebraMap S R)

/-- The inverse affine determinant-dual comparison evaluates the local
representative of a linear functional on the local representative of the
same native exterior vector. -/
theorem hilbertFamilyDeterminantDualSheafAffineIso_inv_toOpen_eval
    (U : (Y).Opens) (τ : Module.Dual R (B)) (z : B) :
    schemeModuleInternalHomSectionEval (E) (O[X]) (j ''ᵁ U)
      ((Φ).inv.val.app (op U) (tilde.toOpen (ModuleCat.of R (Module.Dual R (B))) U τ))
      ((hilbertTautologicalExteriorChartIso S a f j hj).inv.val.app (op U) (tilde.toOpen (B) U z)) =
    (j.appIso U).inv (tilde.toOpen (ModuleCat.of R R) U (τ z)) := by
  let D := (B)
  let : Module.Projective R D := QtSelection.Algebra.exteriorPower_projective_of_finite_projective R (A) n
  let : Module.Finite R D := inferInstanceAs (Module.Finite R (⋀[R]^n (A)))
  let : Module.FinitePresentation R D := Module.finitePresentation_of_projective R D
  exact schemeModuleInternalDualAffineChartIso_inv_toOpen_eval j (E) D
    (hilbertTautologicalExteriorChartIso S a f j hj) U τ z

end QtSelection.Geometry.MonomialChart.Atlas
