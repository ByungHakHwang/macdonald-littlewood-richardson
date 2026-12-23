import QtSelection.Geometry.Character.GraphClosureEmptyOrderedNormalization
import QtSelection.Geometry.Character.GraphClosureGlobalSignTensorQuotient

/-!
# The closed graph tensor comparison for two empty inputs
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open QtSelection.Geometry.Canonical

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable (K : Type u) [Field K]

local notation "j" => (hilbertUnionGraphMap K 0 0).imageι
local notation "In" => emptyBothOrderedInputSignSheaf K
local notation "Out" => emptyBothMatchingSignSheaf K
local notation "r" => emptyBothOrderedSignRestriction K
local notation "q" => schemeModuleClosedTensorQuotient (j) (In)

/-- In bidegree `(0,0)` the actual graph tensor quotient is the canonical
restriction from the input sign sheaf to the matching sign sheaf. -/
theorem exists_emptyBothOrderedMatchingSignSheafIso :
    ∃ e : schemeModuleTensor (schemeClosedStructureModule (j)) (In) ≅ Out,
      (q) ≫ e.hom = r := by
  let _ : IsIso (j) := emptyBothGraphClosure_isIso K
  let u := SheafOfModules.unitToPushforwardObjUnit (j).toRingCatSheafHom
  let _ : IsIso u := Scheme.Modules.Hom.isIso_iff_isIso_app.mpr (fun U ↦ by
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (ConcreteCategory.bijective_of_isIso ((j).app U)))
  let t := schemeModuleTensorCongrIso (asIso u) (Iso.refl (In))
  let _ : IsIso (schemeModuleTensorMap u (𝟙 (In))) :=
    inferInstanceAs (IsIso t.hom)
  let _ : IsIso (q) := inferInstanceAs (IsIso
    ((schemeModuleTensorLeftUnitIso (In)).inv ≫ schemeModuleTensorMap u (𝟙 (In))))
  let _ : IsIso ((r) ≫ (emptyBothMatchingSignSheafUnitIso K).hom) := by
    rw [emptyBothOrderedSignRestriction_unit]
    infer_instance
  let _ : IsIso (r) := IsIso.of_isIso_comp_right (r) (emptyBothMatchingSignSheafUnitIso K).hom
  refine ⟨(asIso (q)).symm ≪≫ asIso (r), ?_⟩
  simp

end QtSelection.Geometry.Character
