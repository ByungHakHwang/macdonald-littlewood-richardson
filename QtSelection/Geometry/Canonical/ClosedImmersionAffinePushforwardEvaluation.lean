import QtSelection.Geometry.Canonical.ClosedImmersionAffinePushforward
import QtSelection.Geometry.Canonical.ClosedImmersionModuleStalk
import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenPullbackUnit
import QtSelection.Geometry.Canonical.TildeAffinePushforwardNaturality

/-!
# Evaluation of the affine closed direct image on native sections
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

open Stacks.AlgebraicGeometry.QuasicoherentBaseChange QtSelection.Geometry.Cohomology

universe u

set_option backward.isDefEq.respectTransparency false

/-- A section generator of the associated module becomes the native section
restricted from the original affine open. -/
theorem quasicoherentRestrictFromSpecIsoTildeSections_inv_toOpen {X : Scheme.{u}}
    (M : X.Modules) [M.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U)
    (W : (Spec Γ(X, U)).Opens) (m : Γ(M, U)) :
    (quasicoherentRestrictFromSpecIsoTildeSections M hU).inv.app W
        (tilde.toOpen (ModuleCat.of Γ(X, U) Γ(M, U)) W m) =
      M.presheaf.map (homOfLE (fromSpec_image_le hU W)).op m := by
  let RingU := Γ(X, U)
  let H := M.restrict hU.fromSpec
  let P := ModuleCat.of RingU Γ(M, U)
  let G := moduleSpecΓFunctor (R := RingU)
  let e := (schemeModuleFromSpecTopSectionEquiv M hU).toModuleIso
  let k : P ⟶ (G).obj H := e.inv
  let hTop : hU.fromSpec ''ᵁ (⊤ : (Spec RingU).Opens) = U :=
    (hU.fromSpec.image_top_eq_opensRange).trans hU.opensRange_fromSpec
  let α : op (⊤ : (Spec RingU).Opens) ⟶ op W := W.leTop.op
  change H.fromTildeΓ.app W ((tilde.map k).app W (tilde.toOpen P W m)) = _
  calc
    _ = H.fromTildeΓ.app W (tilde.toOpen ((G).obj H) W (k m)) :=
      congrArg (H.fromTildeΓ.app W) (tilde_map_app_toOpen k W m)
    _ = H.presheaf.map α (k m) :=
      congrArg (fun f ↦ f (k m)) (H.toOpen_fromTildeΓ_app W)
    _ = M.presheaf.map (hU.fromSpec.opensFunctor.map α.unop).op
        (M.presheaf.map (eqToHom hTop).op m) :=
      congrArg (H.presheaf.map α) (schemeModuleFromSpecTopSectionEquiv_symm_apply M hU m)
    _ = _ := by
      rw [← Functor.map_comp_apply]
      exact congrArg (fun t ↦ M.presheaf.map t m) (Subsingleton.elim _ _)

end QtSelection.Geometry.Canonical
