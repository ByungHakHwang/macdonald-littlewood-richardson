import QtSelection.Geometry.Canonical.SchemeModuleDualHomStalk
import QtSelection.Geometry.MonomialChart.Atlas.TautologicalDeterminantChartEvaluation
import QtSelection.Geometry.MonomialChart.Atlas.TautologicalDeterminantClassifiedChart
import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyAffineGeneratorRestriction
import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyPolynomialSections

/-!
# Invariant evaluation of the actual determinant on global polynomial wedges
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace QtSelection.Geometry.Canonical

/-- Restriction of a wedge section is the wedge of its restrictions. -/
theorem affineChartExteriorWedgeSection_restrict {X : Scheme.{u}} (M : X.Modules)
    {U V : X.Opens} (h : V ≤ U) (n : ℕ) (v : Fin n → Γ(M, U)) :
    (schemeModuleExterior M n).val.map (homOfLE h).op
        (affineChartExteriorWedgeSection M U n v) =
      affineChartExteriorWedgeSection M V n (fun i ↦ M.val.map (homOfLE h).op (v i)) := by
  let P := exteriorPresheaf M.val n
  let η := CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf
  let r := (homOfLE h).op
  let MU : ModuleCat.{u} Γ(X, U) := M.val.obj (op U)
  let MV : ModuleCat.{u} Γ(X, V) := M.val.obj (op V)
  let w : P.obj (op U) := ModuleCat.exteriorPower.mk (R := Γ(X, U)) (M := MU) v
  have hw : P.map r w = ModuleCat.exteriorPower.mk (R := Γ(X, V)) (M := MV)
      (fun i ↦ M.val.map r (v i)) :=
    exteriorModuleRestrict_mk (X.presheaf.map r) (M.val.map r) n v
  have hη := congr($(η.naturality r) w)
  exact hη.symm.trans (congrArg (η.app (op V)) hw)

variable {X : Scheme.{u}} (M : X.Modules)

local notation "O" => SheafOfModules.unit X.ringCatSheaf
local notation "D" => schemeModuleInternalHom M (O)

/-- Evaluating an internal dual on a global section defines a sheaf map
to the structure module. -/
def schemeModuleGlobalDualEvaluation (m : Γ(M, ⊤)) : D ⟶ O :=
  ⟨{
    app := fun U ↦ by
      let e : Γ(D, U.unop) →ₗ[Γ(X, U.unop)] Γ(O, U.unop) :=
        (schemeModuleInternalHomSectionEval M (O) U.unop).flip
          (M.val.map (homOfLE (le_top : U.unop ≤ ⊤)).op m)
      exact ModuleCat.ofHom (X := (D).val.obj U) (Y := (O).val.obj U) e
    naturality := fun {U V} r ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro l
      let u := (homOfLE (le_top : U.unop ≤ ⊤)).op
      let v := (homOfLE (le_top : V.unop ≤ ⊤)).op
      have hr : M.val.map r (M.val.map u m) = M.val.map v m :=
        (M.val.map_comp_apply u r m).symm.trans (M.val.congr_map_apply (Subsingleton.elim _ _) m)
      exact ((schemeModuleInternalHomSectionEval_restriction r.unop l (M.val.map u m)).trans
        (congrArg (schemeModuleInternalHomSectionEval M (O) V.unop ((D).val.map r l)) hr)).symm
  }⟩

theorem schemeModuleGlobalDualEvaluation_app (m : Γ(M, ⊤)) (U : X.Opens)
    (l : Γ(D, U)) :
    (schemeModuleGlobalDualEvaluation M m).app U l =
    schemeModuleInternalHomSectionEval M (O) U l
      (M.val.map (homOfLE (le_top : U ≤ ⊤)).op m) :=
  rfl

end QtSelection.Geometry.Canonical

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical QuadraticChart

variable (S : Type u) [CommRing S] {X : Scheme.{u}}
  (a : X ⟶ Spec (CommRingCat.of S)) {n : ℕ} (f : X ⟶ hilbertScheme S n)

local notation "M" => hilbertTautologicalModule S a f
local notation "E" => schemeModuleExterior (M) n
local notation "L" => hilbertFamilyDeterminantDualSheaf S a f
local notation "O" => SheafOfModules.unit X.ringCatSheaf
local notation "PS" => Plane (R := S)

/-- A tuple of polynomials determines an exterior section on the whole
family base. -/
def hilbertTautologicalPolynomialWedge (v : Fin n → PS) : Γ(E, ⊤) :=
  affineChartExteriorWedgeSection (M) ⊤ n (fun i ↦ hilbertTautologicalPolynomialSection S a f (v i))

/-- The intrinsic evaluation by a global wedge of polynomial sections. -/
def hilbertTautologicalDeterminantPolynomialEvaluation (v : Fin n → PS) : L ⟶ O :=
  schemeModuleGlobalDualEvaluation (E) (hilbertTautologicalPolynomialWedge S a f v)

set_option hygiene false
local notation "Y" => Spec (CommRingCat.of R)
local notation "Z" => hilbertUniversalFamilyScheme S a f
local notation "p" => hilbertUniversalFamilyToBase S a f
local notation "I" => (familyOfAffineHilbertPoint S n (j ≫ f)).ideal
local notation "A" => ModuleCat.of R (Plane (R := R) ⧸ (I))
local notation "B" => (A).exteriorPower n
local notation "D" => ModuleCat.of R (Module.Dual R (B))
local notation "cov" => hilbertFamilyDeterminantDualSheafAffineIso S a f j hj
local notation "ext" => hilbertTautologicalExteriorChartIso S a f j hj
set_option hygiene true

variable {R : Type u} [CommRing R] [Algebra S R]
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j] (hj : j ≫ a = Spec.algebraMap S R)

/-- In every affine chart the same polynomial wedge is represented by
the wedge of the corresponding quotient classes. -/
theorem hilbertTautologicalPolynomialWedge_restrict (U : (Y).Opens) (v : Fin n → PS) :
    (E).val.map (homOfLE (le_top : j ''ᵁ U ≤ ⊤)).op
        (hilbertTautologicalPolynomialWedge S a f v) =
    (ext).inv.app U (tilde.toOpen (R := CommRingCat.of R) (B) U
      (ModuleCat.exteriorPower.mk (fun i ↦ Ideal.Quotient.mk (I)
        (MvPolynomial.map (algebraMap S R) (v i))))) := by
  let z (i : Fin n) : A := Ideal.Quotient.mk (I) (MvPolynomial.map (algebraMap S R) (v i))
  let m (i : Fin n) := hilbertTautologicalPolynomialSection S a f (v i)
  let aU := hilbertTautologicalModuleAffineIso S a f j hj
  let hU := (p).preimage_mono (j.image_le_opensRange U)
  have hv (i : Fin n) : (M).val.map (homOfLE (le_top : j ''ᵁ U ≤ ⊤)).op (m i) =
      aU.inv.app U (tilde.toOpen (R := CommRingCat.of R) (A) U (z i)) := by
    have h : (Z).presheaf.map (homOfLE hU).op
        ((Z).presheaf.map (homOfLE (le_top : (p) ⁻¹ᵁ j.opensRange ≤ ⊤)).op (m i)) =
        (M).val.map (homOfLE (le_top : j ''ᵁ U ≤ ⊤)).op (m i) := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      exact congrArg (fun r ↦ (Z).presheaf.map r (m i)) (Subsingleton.elim _ _)
    have hm := hilbertTautologicalPolynomialSection_restrict S a f j hj (v i)
    exact (h.symm.trans (congrArg ((Z).presheaf.map (homOfLE hU).op) hm)).trans
      (hilbertTautologicalModuleAffineIso_inv_toOpen_restriction S a f j hj U (z i)).symm
  have he := affineChartExteriorWedgeSection_restrict (M) (le_top : j ''ᵁ U ≤ ⊤) n m
  have hx := hilbertTautologicalExteriorChartIso_inv_toOpen_mk S a f j hj U z
  exact he.trans <| (congrArg (affineChartExteriorWedgeSection (M) (j ''ᵁ U) n)
    (funext hv)).trans hx.symm

/-- On the native dual generators, evaluating the same global wedge is
the naive evaluation in the affine quotient algebra. -/
theorem hilbertTautologicalDeterminantPolynomialEvaluation_app_inv_toOpen
    (U : (Y).Opens) (v : Fin n → PS) (l : D) :
    (hilbertTautologicalDeterminantPolynomialEvaluation S a f v).app (j ''ᵁ U)
      ((cov).inv.app U (tilde.toOpen (R := CommRingCat.of R) (D) U l)) =
    (j.appIso U).inv (tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of R R) U
      (l (ModuleCat.exteriorPower.mk (fun i ↦ Ideal.Quotient.mk (I)
        (MvPolynomial.map (algebraMap S R) (v i)))))) := by
  change (schemeModuleGlobalDualEvaluation (E) (hilbertTautologicalPolynomialWedge S a f v)).app
    (j ''ᵁ U) _ = _
  rw [schemeModuleGlobalDualEvaluation_app, hilbertTautologicalPolynomialWedge_restrict S a f j hj]
  exact hilbertFamilyDeterminantDualSheafAffineIso_inv_toOpen_eval S a f j hj U l _

/-- The polynomial evaluation formula also holds when the affine
determinant is presented in any family classified by the chart. -/
theorem hilbertTautologicalDeterminantPolynomialEvaluation_app_inv_toOpen_ofFamily
    (F : AffineFamily PlaneVar R n) (hF : familyOfAffineHilbertPoint S n (j ≫ f) = F)
    (U : (Y).Opens) (v : Fin n → PS)
    (l : Module.Dual R (⋀[R]^n (Plane (R := R) ⧸ F.ideal))) :
    let W := ModuleCat.of R (Module.Dual R (⋀[R]^n (Plane (R := R) ⧸ F.ideal)))
    (hilbertTautologicalDeterminantPolynomialEvaluation S a f v).app (j ''ᵁ U)
      ((hilbertFamilyDeterminantDualSheafAffineIsoOfFamily S a f j hj F hF).inv.app U
        (tilde.toOpen (R := CommRingCat.of R) W U l)) =
    (j.appIso U).inv (tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of R R) U
      (l (exteriorPower.ιMulti R n (fun i ↦ Ideal.Quotient.mk F.ideal
        (MvPolynomial.map (algebraMap S R) (v i)))))) := by
  subst F
  exact hilbertTautologicalDeterminantPolynomialEvaluation_app_inv_toOpen S a f j hj U v l

end QtSelection.Geometry.MonomialChart.Atlas
