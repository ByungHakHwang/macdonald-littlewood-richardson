import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenPullbackUnit
import QtSelection.Geometry.Canonical.SpecLinearSectionsComparison
import QtSelection.Geometry.Canonical.SchemeModuleDualHomRestriction

/-!
# Native affine sections of the internal Hom
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite PresheafOfModules

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

set_option hygiene false
local notation "RingU" => Γ(X, U)
local notation "j" => hU.fromSpec
local notation "G" => moduleSpecΓFunctor (R := RingU)
local notation "D" => schemeModuleInternalHom M N
set_option hygiene true

variable {X : Scheme.{u}} (M N : X.Modules) [M.IsQuasicoherent]
  {U : X.Opens} (hU : IsAffineOpen U)

/-- On an affine open, the actual internal Hom sections are the linear
maps between the actual source and target sections. -/
private def affineInternalHomSectionsEquivRaw : Γ(D, U) ≃ₗ[RingU] (Γ(M, U) →ₗ[RingU] Γ(N, U)) :=
  (schemeModuleFromSpecTopSectionEquiv D hU).symm.trans
    (((G).mapIso (schemeModuleInternalHomRestrictIso j M N)).toLinearEquiv.trans
      ((specModuleInternalHomSectionOverBaseEquiv RingU (M.restrict j) (N.restrict j)).trans
        (LinearEquiv.arrowCongr (schemeModuleFromSpecTopSectionEquiv M hU)
          (schemeModuleFromSpecTopSectionEquiv N hU))))

/-- The comparison applies an internal Hom section by its native
evaluation on the original open. -/
private theorem affineInternalHomSectionsEquivRaw_apply
    (φ : Γ(D, U)) (x : Γ(M, U)) :
    affineInternalHomSectionsEquivRaw M N hU φ x =
      schemeModuleInternalHomSectionEval M N U φ x := by
  let eD := schemeModuleFromSpecTopSectionEquiv D hU
  let eM := schemeModuleFromSpecTopSectionEquiv M hU
  let eN := schemeModuleFromSpecTopSectionEquiv N hU
  let J := schemeModuleInternalHomRestrictIso j M N
  let V := j ''ᵁ (⊤ : (Spec RingU).Opens)
  let hv : V = U := (Scheme.Hom.image_top_eq_opensRange j).trans hU.opensRange_fromSpec
  let t := (eqToHom hv).op
  apply eN.symm.injective
  change eN.symm (eN (specModuleInternalHomSectionOverBaseEquiv RingU (M.restrict j) (N.restrict j)
    (J.hom.app ⊤ (eD.symm φ)) (eM.symm x))) = _
  rw [LinearEquiv.symm_apply_apply, specModuleInternalHomSectionOverBaseEquiv_apply]
  change ((schemeModuleInternalHomRestrictMap j M N).app ⊤ (eD.symm φ)).1 (𝟙 (op ⊤)) (eM.symm x) = _
  rw [schemeModuleInternalHomRestrictMap_apply]
  have hid : ((j).opensFunctor.op).map (𝟙 (op (⊤ : (Spec RingU).Opens))) = 𝟙 (op V) :=
    Subsingleton.elim _ _
  refine (InternalHom.congr_app (eD.symm φ) hid (eM.symm x)).trans ?_
  change ((D).val.map t φ).1 (𝟙 (op V)) (M.val.map t x) =
    N.val.map t (φ.1 (𝟙 (op U)) x)
  exact (InternalHom.congr_app φ (Category.comp_id t) _).trans
    ((InternalHom.congr_app φ (Category.id_comp t).symm _).trans (φ.2 (𝟙 (op U)) t x).symm)

/-- Native evaluation gives the affine internal Hom section isomorphism. -/
def schemeModuleAffineInternalHomSectionsEquiv : Γ(D, U) ≃ₗ[RingU] (Γ(M, U) →ₗ[RingU] Γ(N, U)) := by
  let e := affineInternalHomSectionsEquivRaw M N hU
  let l := schemeModuleInternalHomSectionEval M N U
  have h : ⇑e = ⇑l := by
    funext φ
    apply LinearMap.ext
    exact affineInternalHomSectionsEquivRaw_apply M N hU φ
  exact LinearEquiv.ofBijective l (h ▸ e.bijective)

/-- The affine internal Hom comparison applies the native evaluator. -/
@[simp]
theorem schemeModuleAffineInternalHomSectionsEquiv_apply (φ : Γ(D, U)) (x : Γ(M, U)) :
    schemeModuleAffineInternalHomSectionsEquiv M N hU φ x =
      schemeModuleInternalHomSectionEval M N U φ x := rfl

end QtSelection.Geometry.Canonical
