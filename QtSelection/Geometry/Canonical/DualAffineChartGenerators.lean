import QtSelection.Geometry.Canonical.SchemeModuleInternalHomChartEvaluation
import QtSelection.Geometry.Canonical.TildeInternalHom

/-!
# Native generators of the affine chart of an internal dual
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

local notation "O[" V "]" => SheafOfModules.unit (V).ringCatSheaf

set_option hygiene false
local notation "Y" => Spec R
set_option hygiene true

variable {X : Scheme.{u}} {R : CommRingCat.{u}}
  (j : Spec R ⟶ X) [IsOpenImmersion j] (M : X.Modules)
  (D : ModuleCat.{u} R) [Module.FinitePresentation R D]
  (e : M.restrict j ≅ tilde D)

/-- The internal dual of an affine chart module is the associated dual of
its native coefficient module. -/
def schemeModuleInternalDualAffineChartIso :
    (schemeModuleInternalHom M (O[X])).restrict j ≅ tilde (ModuleCat.of R (Module.Dual R D)) := by
  let T := M.restrict j
  let eR := schemeModuleInternalHomRestrictIso j M (O[X])
  let eO : schemeModuleInternalHom T (Scheme.Modules.restrict (O[X]) j) ≅ schemeModuleInternalHom T (O[Y]) :=
    (SheafOfModules.fullyFaithfulForget (Y).ringCatSheaf).preimageIso
      ((PresheafOfModules.ihomFunctor (R := (Y).presheaf) T.val).mapIso
        ((SheafOfModules.forget (Y).ringCatSheaf).mapIso (Scheme.Modules.restrictUnitIso j)))
  let eD : schemeModuleInternalHom T (O[Y]) ≅ schemeModuleInternalHom (tilde D) (O[Y]) :=
    (schemeModuleInternalHomFunctor (O[Y])).mapIso e.symm.op
  exact eR ≪≫ eO ≪≫ eD ≪≫ tildeInternalHomIso D (ModuleCat.of R R)

/-- The inverse dual comparison evaluates the local representative of a
linear functional on the local representative of a native vector. -/
theorem schemeModuleInternalDualAffineChartIso_inv_toOpen_eval
    (U : (Y).Opens) (τ : Module.Dual R D) (z : D) :
    schemeModuleInternalHomSectionEval M (O[X]) (j ''ᵁ U)
      ((schemeModuleInternalDualAffineChartIso j M D e).inv.val.app (op U)
        (tilde.toOpen (ModuleCat.of R (Module.Dual R D)) U τ))
      (e.inv.val.app (op U) (tilde.toOpen D U z)) =
    (j.appIso U).inv (tilde.toOpen (ModuleCat.of R R) U (τ z)) := by
  let T := M.restrict j
  let eR := schemeModuleInternalHomRestrictIso j M (O[X])
  let eUnit := Scheme.Modules.restrictUnitIso j
  let eO : schemeModuleInternalHom T (Scheme.Modules.restrict (O[X]) j) ≅ schemeModuleInternalHom T (O[Y]) :=
    (SheafOfModules.fullyFaithfulForget (Y).ringCatSheaf).preimageIso
      ((PresheafOfModules.ihomFunctor (R := (Y).presheaf) T.val).mapIso
        ((SheafOfModules.forget (Y).ringCatSheaf).mapIso eUnit))
  let eD : schemeModuleInternalHom T (O[Y]) ≅ schemeModuleInternalHom (tilde D) (O[Y]) :=
    (schemeModuleInternalHomFunctor (O[Y])).mapIso e.symm.op
  let i := tildeInternalHomIso (R := R) D (ModuleCat.of R R)
  let x := tilde.toOpen D U z
  let y := e.inv.val.app (op U) x
  let v := tilde.toOpen (ModuleCat.of R (Module.Dual R D)) U τ
  let φ := (schemeModuleInternalDualAffineChartIso j M D e).inv.val.app (op U) v
  let ψ := eR.hom.val.app (op U) φ
  let χ := eO.hom.val.app (op U) ψ
  let ζ := eD.hom.val.app (op U) χ
  have hΦ : (schemeModuleInternalDualAffineChartIso j M D e).inv ≫ eR.hom ≫ eO.hom ≫ eD.hom = i.inv := by
    change (eR ≪≫ eO ≪≫ eD ≪≫ i).inv ≫ eR.hom ≫ eO.hom ≫ eD.hom = _
    simp
  have hv : ζ = i.inv.val.app (op U) v := by
    rw [← hΦ]
    rfl
  have h₀ := schemeModuleInternalHomRestrictIso_hom_sectionEval j M (O[X]) U φ y
  have h₁ := schemeModuleChartInternalHomPostcomp_sectionEval T eUnit.hom U ψ y
  change schemeModuleInternalHomSectionEval T (O[Y]) U χ y =
      (j.appIso U).hom (schemeModuleInternalHomSectionEval T (Scheme.Modules.restrict (O[X]) j) U ψ y) at h₁
  have h₂ := schemeModuleInternalHomSectionEval_precomp (N := O[Y]) e.inv U χ
  have h₃ : schemeModuleInternalHomSectionEval (tilde D) (O[Y]) U ζ x =
      tilde.toOpen (ModuleCat.of R R) U (τ z) :=
    (congrArg (fun s ↦ schemeModuleInternalHomSectionEval (tilde D) (O[Y]) U s x) hv).trans
      (tildeInternalHomIso_inv_toOpen_eval D (ModuleCat.of R R) U τ z)
  apply (ConcreteCategory.bijective_of_isIso (j.appIso U).hom).1
  change (j.appIso U).hom (schemeModuleInternalHomSectionEval M (O[X]) (j ''ᵁ U) φ y) =
    (j.appIso U).hom ((j.appIso U).inv (tilde.toOpen (ModuleCat.of R R) U (τ z)))
  rw [Iso.inv_hom_id_apply]
  exact (congrArg (j.appIso U).hom h₀.symm).trans
    (h₁.symm.trans ((congrArg (fun g ↦ g x) h₂).symm.trans h₃))

end QtSelection.Geometry.Canonical
