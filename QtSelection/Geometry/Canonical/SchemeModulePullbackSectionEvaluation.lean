import QtSelection.Geometry.Canonical.SchemeModuleInternalDualPullback
import QtSelection.Geometry.Canonical.SchemeModulePullbackSectionRestriction
import QtSelection.Geometry.Canonical.SchemeModuleTensorPullbackNaturality

/-!
# Evaluation of a pulled-back map to the structure module
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  {M : Y.Modules} (a : M ⟶ SheafOfModules.unit Y.ringCatSheaf)

/-- Evaluating a pulled-back functional on the pullback of a section gives
the actual section-ring map applied to its original value. -/
theorem schemeModulePullbackStructureMap_app_sectionOnLE
    {U : Y.Opens} {V : X.Opens} (hV : V ≤ f ⁻¹ᵁ U) (x : Γ(M, U)) :
    (((Scheme.Modules.pullback f).map a) ≫ (schemeModulePullbackUnitIso f).hom).app V
      (schemeModulePullbackSectionOnLE f M hV x) = f.appLE U V hV (a.app U x) := by
  let L := Scheme.Modules.pullback f
  let T := SheafOfModules.unit X.ringCatSheaf
  let e := (L).map a ≫ (schemeModulePullbackUnitIso f).hom
  let r := (homOfLE hV).op
  let t := schemeModulePullbackSectionHom f M U x
  have he : e.app (f ⁻¹ᵁ U) t = f.app U (a.app U x) :=
    (congrArg ((schemeModulePullbackUnitIso f).hom.app (f ⁻¹ᵁ U))
      (schemeModulePullbackSectionHom_naturality f a U x)).trans
      (schemeModulePullbackUnitIso_hom_section f U (a.app U x))
  change e.app V (((L).obj M).val.map r t) = _
  exact (PresheafOfModules.naturality_apply e.val r t).trans
    (congrArg (T.val.map r) he)

end QtSelection.Geometry.Canonical
