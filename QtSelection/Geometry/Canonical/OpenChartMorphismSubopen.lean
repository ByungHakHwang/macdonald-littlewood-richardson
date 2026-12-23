import QtSelection.Geometry.Canonical.OpenChartMorphismCoordinate

/-!
# Evaluating a chart comparison at a specified ambient subopen
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "V₀" => j.opensRange
local notation "a" => j.isoOpensRange.inv
set_option hygiene true

variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] {M N : X.Modules}

private theorem moduleIsoOnChartImage_hom_apply_aux (e : M.restrict j ≅ N.restrict j)
    (W : (V₀).toScheme.Opens) (U : Y.Opens) (hU : (a) ''ᵁ W = U)
    (V : X.Opens) (hV : (V₀).ι ''ᵁ W = V) (h : j ''ᵁ U = V)
    (hle : V ≤ V₀) (z : Γ(M, V)) :
    moduleMorphismOnOpen (V₀) (moduleIsoOnChartImage j e).hom hle z =
      N.presheaf.map (eqToHom h.symm).op
        (e.hom.app U (M.presheaf.map (eqToHom h).op z)) := by
  subst U
  subst V
  exact moduleIsoOnChartImage_hom_apply j e W z

/-- On any ambient subopen that is the image of a chart open, the two actual
section maps agree under transport along that open equality. -/
theorem moduleIsoOnChartImage_hom_apply_subopen (e : M.restrict j ≅ N.restrict j)
    (U : Y.Opens) (V : X.Opens) (h : j ''ᵁ U = V) (hle : V ≤ V₀) (z : Γ(M, V)) :
    moduleMorphismOnOpen (V₀) (moduleIsoOnChartImage j e).hom hle z =
      N.presheaf.map (eqToHom h.symm).op
        (e.hom.app U (M.presheaf.map (eqToHom h).op z)) := by
  let W := j.isoOpensRange.hom ''ᵁ U
  have hU : (a) ''ᵁ W = U := by
    exact (Scheme.Hom.comp_image j.isoOpensRange.hom (a) U).symm.trans
      ((openImmersion_image_congr j.isoOpensRange.hom_inv_id U).trans (Scheme.Hom.id_image U))
  have hV : (V₀).ι ''ᵁ W = V := by
    rw [← moduleChartImage_open_eq j W, hU]
    exact h
  exact moduleIsoOnChartImage_hom_apply_aux j e W U hU V hV h hle z

/-- The inverse chart comparison has the same subopen evaluation formula. -/
theorem moduleIsoOnChartImage_inv_apply_subopen (e : M.restrict j ≅ N.restrict j)
    (U : Y.Opens) (V : X.Opens) (h : j ''ᵁ U = V) (hle : V ≤ V₀) (z : Γ(N, V)) :
    moduleMorphismOnOpen (V₀) (moduleIsoOnChartImage j e).inv hle z =
      M.presheaf.map (eqToHom h.symm).op
        (e.inv.app U (N.presheaf.map (eqToHom h).op z)) := by
  have he : (moduleIsoOnChartImage j e.symm).hom = (moduleIsoOnChartImage j e).inv := by
    simp only [moduleIsoOnChartImage, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc]
  rw [← he]
  exact moduleIsoOnChartImage_hom_apply_subopen j e.symm U V h hle z

end QtSelection.Geometry.Canonical
