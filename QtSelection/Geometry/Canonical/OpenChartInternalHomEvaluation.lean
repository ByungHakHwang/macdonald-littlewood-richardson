import QtSelection.Geometry.Canonical.OpenChartMorphismSubopen
import QtSelection.Geometry.Canonical.SchemeModuleDualHom

/-!
# Comparing internal-Hom evaluations on an ambient chart subopen
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u


variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
  {M G P W : X.Modules}
  (f : M ⟶ schemeModuleInternalHom P W) (e : M.restrict j ≅ G.restrict j)

/-- Evaluating the inverse comparison at a transported pair of chart
sections gives the corresponding transport of its native evaluation. -/
theorem moduleIsoOnChartImage_inv_apply_sectionEval_subopen
    (U : Y.Opens) (V : X.Opens) (h : j ''ᵁ U = V) (hle : V ≤ j.opensRange)
    (z : Γ(G, j ''ᵁ U)) (x : Γ(P, j ''ᵁ U)) :
    schemeModuleInternalHomSectionEval P W V
      (f.app V (moduleMorphismOnOpen j.opensRange (moduleIsoOnChartImage j e).inv hle
        (G.presheaf.map (eqToHom h.symm).op z))) (P.presheaf.map (eqToHom h.symm).op x) =
    W.presheaf.map (eqToHom h.symm).op
      (schemeModuleInternalHomSectionEval P W (j ''ᵁ U)
        (f.app (j ''ᵁ U) (e.inv.app U z)) x) := by
  subst V
  have he := moduleIsoOnChartImage_inv_apply_subopen j e U (j ''ᵁ U) rfl hle z
  simp only [eqToHom_refl, op_id] at he ⊢
  rw [M.presheaf.map_id, G.presheaf.map_id] at he
  rw [G.presheaf.map_id, P.presheaf.map_id, W.presheaf.map_id]
  exact congrArg (fun z ↦ schemeModuleInternalHomSectionEval P W (j ''ᵁ U)
    (f.app (j ''ᵁ U) z) x) he

end QtSelection.Geometry.Canonical
