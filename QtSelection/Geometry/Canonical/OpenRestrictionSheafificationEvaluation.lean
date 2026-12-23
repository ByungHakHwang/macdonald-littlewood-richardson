import QtSelection.Geometry.Canonical.AffineSheafificationEvaluation

/-!
# Evaluation of sheafification under open restriction
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false

/-- After sheafifying a map to a restricted presheaf, evaluation on the
sheafification unit is the original map followed by the ambient unit. -/
theorem schemePresheafRestrictSheafificationIso_map_toSheafify {X Y : Scheme.{u}}
    (j : X ⟶ Y) [IsOpenImmersion j]
    {P : X.PresheafOfModules} {Q : Y.PresheafOfModules}
    (t : P ⟶ (schemePresheafRestrict j).obj Q) :
    let L := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
    let F := Scheme.Modules.toPresheaf X
    let G := PresheafOfModules.toPresheaf X.ringCatSheaf.obj
    CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf ≫
        F.map (L.map t ≫ (schemePresheafRestrictSheafificationIso j Q).hom) =
      G.map t ≫ Functor.whiskerLeft j.opensFunctor.op
        (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) Q.presheaf) := by
  let L := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let F := Scheme.Modules.toPresheaf X
  let G := PresheafOfModules.toPresheaf X.ringCatSheaf.obj
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let η (T : X.PresheafOfModules) := CategoryTheory.toSheafify (Opens.grothendieckTopology X) T.presheaf
  let Q' := (schemePresheafRestrict j).obj Q
  let e := (schemePresheafRestrictSheafificationIso j Q).hom
  have h := congrArg (fun g ↦ G.map g) (adj.unit.naturality t)
  simp only [Functor.map_comp] at h
  change G.map t ≫ η Q' = η P ≫ F.map (L.map t) at h
  change η P ≫ F.map (L.map t ≫ e) = _
  rw [F.map_comp, ← Category.assoc, ← h, Category.assoc,
    schemePresheafRestrictSheafificationIso_hom_toSheafify]

end QtSelection.Geometry.Canonical
