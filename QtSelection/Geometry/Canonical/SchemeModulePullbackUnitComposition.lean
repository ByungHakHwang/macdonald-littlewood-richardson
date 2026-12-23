import QtSelection.Geometry.Canonical.SchemeModuleTensorPullback

/-!
# The pullback unit under composition and open restriction
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false

variable {X Y Z : Scheme.{u}}

/-- Under the composition isomorphism, pulling back a section along a
composite agrees with the two successive pullback units. -/
theorem schemeModulePullbackComp_inv_app_unit (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Z.Modules) (U : Z.Opens) (m : Γ(M, U)) :
    ((Scheme.Modules.pullbackComp f g).inv.app M).app ((f ≫ g) ⁻¹ᵁ U)
      (schemeModulePullbackSectionHom (f ≫ g) M U m) =
    schemeModulePullbackSectionHom f ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ U)
      (schemeModulePullbackSectionHom g M U m) := by
  let a := Scheme.Modules.pullbackPushforwardAdjunction f
  let b := Scheme.Modules.pullbackPushforwardAdjunction g
  let c := Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)
  let e := Scheme.Modules.pullbackComp f g
  let P := Scheme.Modules.pushforward (f ≫ g)
  let N := (Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f).obj M
  have h := unit_conjugateEquiv (b.comp a) c e.inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv f g] at h
  have hU := congrArg (fun r : M ⟶ P.obj N ↦ r.app U m) h
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Adjunction.comp_unit_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.pushforwardComp_hom_app_app] at hU
  exact hU.symm

/-- On an open immersion, the inverse pullback comparison sends the unit
of a section to that same section on the open subscheme. -/
theorem schemeModuleRestrictFunctorIsoPullback_inv_app_unit (j : X ⟶ Y)
    [IsOpenImmersion j] (M : Y.Modules) (V : X.Opens) (m : Γ(M, j ''ᵁ V)) :
    ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app M).app V
      (((Scheme.Modules.pullback j).obj M).val.map (eqToHom (j.preimage_image_eq V).symm).op
        (schemeModulePullbackSectionHom j M (j ''ᵁ V) m)) = m := by
  let B := Scheme.Modules.pullbackPushforwardAdjunction j
  let A := Scheme.Modules.restrictAdjunction j
  let Q := (Scheme.Modules.restrictFunctor j).obj M
  let P := (Scheme.Modules.pullback j).obj M
  let e := (Scheme.Modules.restrictFunctorIsoPullback j).inv.app M
  let U := j ''ᵁ V
  let h := (eqToHom (j.preimage_image_eq V).symm).op
  have he : (B).unit.app M ≫ (Scheme.Modules.pushforward j).map e = (A).unit.app M :=
    Adjunction.unit_leftAdjointUniq_hom_app B A M
  have hep := congrArg (fun z : M ⟶ (Scheme.Modules.pushforward j).obj Q ↦ z.app U m) he
  change e.app (j ⁻¹ᵁ U) (schemeModulePullbackSectionHom j M U m) =
    ((A).unit.app M).app U m at hep
  rw [show e.app V (P.val.map h (schemeModulePullbackSectionHom j M U m)) =
      Q.val.map h (e.app (j ⁻¹ᵁ U) (schemeModulePullbackSectionHom j M U m)) from
    PresheafOfModules.naturality_apply e.val h _]
  rw [hep, Scheme.Modules.restrictAdjunction_unit_app_app]
  change M.val.map ((j.opensFunctor.map h.unop).op)
    (M.val.map (homOfLE (j.image_preimage_le U)).op m) = m
  rw [← PresheafOfModules.map_comp_apply]
  exact (M.val.congr_map_apply (Subsingleton.elim _ _ : _ = 𝟙 (op U)) m).trans
    (by rw [M.val.map_id]; rfl)

end QtSelection.Geometry.Canonical
