import QtSelection.Algebra.ExteriorDualProjective
import QtSelection.Geometry.Canonical.ExteriorOpenRestriction
import QtSelection.Geometry.Canonical.SchemeModuleDualHomRestriction
import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyAffineSheaf

/-!
# The determinant dual of the tautological Hilbert module
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical QuadraticChart Representable

universe u

set_option quotPrecheck false

variable (S : Type u) [CommRing S]

/-- The dual determinant of a tautological family, defined on the
underlying scheme without choosing any affine frame. -/
def hilbertFamilyDeterminantDualSheaf {X : Scheme.{u}} (a : X ⟶ Spec (CommRingCat.of S))
    {n : ℕ} (f : X ⟶ hilbertScheme S n) : X.Modules :=
  schemeModuleInternalHom (schemeModuleExterior (hilbertTautologicalModule S a f) n)
    (SheafOfModules.unit X.ringCatSheaf)

/-- The dual determinant of the universal tautological module on the Hilbert scheme. -/
def hilbertTautologicalDeterminantDualSheaf (n : ℕ) : (hilbertScheme S n).Modules :=
  hilbertFamilyDeterminantDualSheaf S (hilbertToBase S n) (𝟙 _)

section Affine

set_option hygiene false
local notation "A" => Plane (R := R) ⧸ (familyOfAffineHilbertPoint S n (j ≫ f)).ideal
local notation "Y" => Spec (CommRingCat.of R)
local notation "O[" V "]" => SheafOfModules.unit (V).ringCatSheaf
local notation "M" => hilbertTautologicalModule S a f
local notation "E" => schemeModuleExterior (M) n
set_option hygiene true

variable {X : Scheme.{u}} (a : X ⟶ Spec (CommRingCat.of S)) {n : ℕ}
  (f : X ⟶ hilbertScheme S n) {R : Type u} [CommRing R] [Algebra S R]
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j] (hj : j ≫ a = Spec.algebraMap S R)

include hj in
/-- On an affine chart, the global determinant dual is the sheaf of
the linear dual of the top exterior power of the actual family algebra. -/
def hilbertFamilyDeterminantDualSheafAffineIso :
    (hilbertFamilyDeterminantDualSheaf S a f).restrict j ≅
      tilde (ModuleCat.of R (Module.Dual R (⋀[R]^n A))) := by
  let A₀ := ModuleCat.of R A
  let D := A₀.exteriorPower n
  let eA := hilbertTautologicalModuleAffineIso S a f j hj
  let eE : (E).restrict j ≅ tilde D :=
    schemeModuleExteriorRestrictIso j (M) n ≪≫
      schemeModuleExteriorCongrIso eA n ≪≫ schemeModuleExteriorTildeIso (R := CommRingCat.of R) A₀ n
  let T := (E).restrict j
  let OX : X.Modules := O[X]
  let eR := schemeModuleInternalHomRestrictIso j (E) OX
  let eO : schemeModuleInternalHom T (OX.restrict j) ≅ schemeModuleInternalHom T (O[Y]) :=
    (SheafOfModules.fullyFaithfulForget (Y).ringCatSheaf).preimageIso
      ((PresheafOfModules.ihomFunctor (R := (Y).presheaf) T.val).mapIso
        ((SheafOfModules.forget (Y).ringCatSheaf).mapIso (Scheme.Modules.restrictUnitIso j)))
  let eD : schemeModuleInternalHom T (O[Y]) ≅ schemeModuleInternalHom (tilde D) (O[Y]) :=
    (schemeModuleInternalHomFunctor (O[Y])).mapIso eE.symm.op
  let : Module.Projective R D := QtSelection.Algebra.exteriorPower_projective_of_finite_projective R A n
  let : Module.Finite R D := inferInstanceAs (Module.Finite R (⋀[R]^n A))
  let : Module.FinitePresentation R D := Module.finitePresentation_of_projective R D
  let ei := tildeInternalHomIso (R := CommRingCat.of R) D (ModuleCat.of R R)
  exact eR ≪≫ eO ≪≫ eD ≪≫ ei

end Affine

end QtSelection.Geometry.MonomialChart.Atlas
