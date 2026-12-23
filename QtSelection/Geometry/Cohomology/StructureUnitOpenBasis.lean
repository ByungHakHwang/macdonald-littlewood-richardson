import QtSelection.Geometry.Cohomology.StructureComparisonVanishing

/-!
# The structure unit on a cofinal family of opens
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace QtSelection.Geometry.Cohomology

universe u

variable {X Y : Scheme.{u}}

/-- The ordinary structure unit is an isomorphism when the section maps
are isomorphisms on a basis of neighborhoods in the target. -/
theorem isIso_structureUnit_of_cofinal_appIso (f : Y ⟶ X)
    (h : ∀ (U : X.Opens) (x : X), x ∈ U →
      ∃ (V : X.Opens), x ∈ V ∧ V ≤ U ∧ IsIso (f.app V)) :
    IsIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) := by
  let T := SheafOfModules.toSheaf X.ringCatSheaf
  let ε := SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  let B : Set X.Opens := {V | IsIso (f.app V)}
  have hB : Opens.IsBasis B := Opens.isBasis_iff_nbhd.mpr (by
    intro U x hx
    obtain ⟨V, hxV, hVU, hIso⟩ := h U x hx
    exact ⟨V, hIso, hxV, hVU⟩)
  have hB' : Opens.IsBasis (Set.range (fun V : B ↦ V.val)) := by
    rw [Subtype.range_coe_subtype]
    exact hB
  have hε : IsIso (T.map ε) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis hB'
    intro V
    change IsIso (Scheme.Modules.Hom.app ε V.val)
    apply (ConcreteCategory.isIso_iff_bijective _).2
    have hV : IsIso (f.app V.val) := V.prop
    exact ConcreteCategory.bijective_of_isIso (f.app V.val)
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  let P := sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}
  have hMap : IsIso (P.map (T.map ε)) := P.map_isIso _
  exact (NatTrans.isIso_iff_isIso_app _).mp hMap (op U)

end QtSelection.Geometry.Cohomology
