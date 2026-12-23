import QtSelection.Geometry.Canonical.ModuleMorphismGluing

/-!
# Evaluating a chart morphism on its ambient image
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

set_option quotPrecheck false
set_option hygiene false
local notation "U" => j.opensRange
local notation "a" => j.isoOpensRange.inv
set_option hygiene true

variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] {M N : X.Modules}

/-- Transport a module isomorphism on a chart to its image open. -/
def moduleIsoOnChartImage (e : M.restrict j ≅ N.restrict j) :
    M.restrict (U).ι ≅ N.restrict (U).ι :=
  (Scheme.Modules.restrictFunctorCongr j.isoOpensRange_inv_comp).symm.app M ≪≫
    (Scheme.Modules.restrictFunctorComp (a) j).app M ≪≫
    (Scheme.Modules.restrictFunctor (a)).mapIso e ≪≫
    (Scheme.Modules.restrictFunctorComp (a) j).symm.app N ≪≫
    (Scheme.Modules.restrictFunctorCongr j.isoOpensRange_inv_comp).app N

/-- The image open computed in the chart equals the image computed in the
canonical open subscheme. -/
theorem moduleChartImage_open_eq (W : (U).toScheme.Opens) :
    j ''ᵁ ((a) ''ᵁ W) = (U).ι ''ᵁ W := by
  rw [← Scheme.Hom.comp_image]
  exact openImmersion_image_congr j.isoOpensRange_inv_comp W

private theorem map_eqToHom_op_comp (Q : X.Modules) {A B C : X.Opens}
    (hAB : A = B) (hBC : B = C) (z : Γ(Q, C)) :
    Q.presheaf.map (eqToHom hAB).op (Q.presheaf.map (eqToHom hBC).op z) =
      Q.presheaf.map (eqToHom (hAB.trans hBC)).op z := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, eqToHom_trans]

/-- The image-open version of a chart isomorphism evaluates by the chart
section map with the input and output transported along the open equality. -/
theorem moduleIsoOnChartImage_hom_apply (e : M.restrict j ≅ N.restrict j)
    (W : (U).toScheme.Opens) (x : Γ(M, (U).ι ''ᵁ W)) :
    moduleMorphismOnOpen (U) (moduleIsoOnChartImage j e).hom
      (show (U).ι ''ᵁ W ≤ U from (Scheme.Hom.image_le_opensRange _ _).trans
        (le_of_eq (Scheme.Opens.opensRange_ι (U)))) x =
    N.presheaf.map (eqToHom (moduleChartImage_open_eq j W).symm).op
      (e.hom.val.app (op ((a) ''ᵁ W))
        (M.presheaf.map (eqToHom (moduleChartImage_open_eq j W)).op x)) := by
  rw [moduleMorphismOnOpen_image]
  change ((moduleIsoOnChartImage j e).hom.app W) x = _
  simp only [moduleIsoOnChartImage, Iso.trans_hom, Iso.symm_hom, Iso.app_hom,
    Functor.mapIso_hom, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.restrictFunctorCongr_inv_app_app, Scheme.Modules.restrictFunctorComp_hom_app_app,
    Scheme.Modules.restrictFunctorCongr_hom_app_app, Scheme.Modules.restrictFunctorComp_inv_app_app,
    ConcreteCategory.comp_apply]
  exact (map_eqToHom_op_comp N _ _ _).trans (congrArg
    (fun y ↦ N.presheaf.map (eqToHom (moduleChartImage_open_eq j W).symm).op (e.hom.val.app (op ((a) ''ᵁ W)) y))
    (map_eqToHom_op_comp M _ _ x))

end QtSelection.Geometry.Canonical
