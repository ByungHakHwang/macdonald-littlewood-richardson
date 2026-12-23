import QtSelection.Geometry.Canonical.ClosedImmersionAffinePushforward
import QtSelection.Geometry.Canonical.TildeAffinePushforwardNaturality

/-!
# Naturality of affine sections of closed direct images
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

open Stacks.AlgebraicGeometry.QuasicoherentBaseChange QtSelection.Geometry.Cohomology

universe u

set_option backward.isDefEq.respectTransparency false

private theorem counitIso_naturality {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    {G : D ⥤ C} (ν : G ⋙ F ⟶ 𝟭 D) {A B : D} (r : A ⟶ B)
    (α : F.obj (G.obj A) ≅ A) (β : F.obj (G.obj B) ≅ B) (hα : α.hom = ν.app A) (hβ : β.hom = ν.app B)
    {A' B' : C} (a : G.obj A ≅ A') (b : G.obj B ≅ B') (h : A' ⟶ B')
    (he : G.map r ≫ b.hom = a.hom ≫ h) :
    r ≫ (β.symm ≪≫ F.mapIso b).hom = (α.symm ≪≫ F.mapIso a).hom ≫ F.map h := by
  have hν : F.map (G.map r) ≫ β.hom = α.hom ≫ r := by
    rw [hα, hβ]
    exact ν.naturality r
  rw [← cancel_epi α.hom]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    Iso.hom_inv_id_assoc, ← F.map_comp, ← he, ← reassoc_of% hν]

/-- The affine associated-sheaf comparison carries a module morphism
restricted to the spectrum to the map on sections of the affine open. -/
theorem quasicoherentRestrictFromSpecIsoTildeSections_hom_naturality {X : Scheme.{u}}
    {U : X.Opens} (hU : IsAffineOpen U) {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (g : M ⟶ N) :
    (Scheme.Modules.restrictFunctor hU.fromSpec).map g ≫
        (quasicoherentRestrictFromSpecIsoTildeSections N hU).hom =
      (quasicoherentRestrictFromSpecIsoTildeSections M hU).hom ≫
        (tilde.functor Γ(X, U)).map (g.val.app (op U)) := by
  let R := Γ(X, U)
  let G := moduleSpecΓFunctor (R := R)
  let J := Scheme.Modules.restrictFunctor hU.fromSpec
  let r := J.map g
  let hTop : hU.fromSpec ''ᵁ (⊤ : (Spec R).Opens) = U :=
    (Scheme.Hom.image_top_eq_opensRange _).trans hU.opensRange_fromSpec
  let e (P : X.Modules) : G.obj (J.obj P) ≅ ModuleCat.of R Γ(P, U) :=
    ((restrictSectionsEquiv P hU ⊤).trans (sectionsCongrSelf P hTop (fromSpec_image_le hU ⊤))).toModuleIso
  have he : G.map r ≫ (e N).hom = (e M).hom ≫ g.val.app (op U) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let t := (eqToHom hTop.symm).op
    change N.presheaf.map t (g.app (hU.fromSpec ''ᵁ ⊤) x) = g.app U (M.presheaf.map t x)
    exact (PresheafOfModules.naturality_apply g.val t x).symm
  exact counitIso_naturality (Scheme.Modules.fromTildeΓNatTrans (R := R)) r
    (asIso (J.obj M).fromTildeΓ) (asIso (J.obj N).fromTildeΓ) rfl rfl (e M) (e N) _ he

end QtSelection.Geometry.Canonical
