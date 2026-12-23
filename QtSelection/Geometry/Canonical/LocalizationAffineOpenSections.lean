import QtSelection.Geometry.Canonical.RelativeCotangent
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion

/-!
# Sections on affine opens under coefficient localization
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false

variable {A : Type u} [CommRing A] {X : Scheme.{u}}
  (π : X ⟶ Spec (CommRingCat.of A)) (M : Submonoid A)

local notation "T" => Localization M
local notation "g" => Spec.algebraMap A T
local notation "Y" => pullback g π
local notation "j" => pullback.snd g π
local notation "s" => pullback.fst g π

/-- The coefficient-localization comparison is an embedding of underlying
spaces, since localizations of affine schemes are preimmersions. -/
theorem pullbackLocalization_isInducing : Topology.IsInducing (j) := by
  let : IsPreimmersion g := IsPreimmersion.of_isLocalization M
  have : IsPreimmersion j := inferInstanceAs (IsPreimmersion (pullback.snd g π))
  exact (j).isEmbedding.isInducing

private theorem affineOpen_ι_appTop_comp_topIso {Z : Scheme.{u}} (U : Z.Opens) :
    U.ι.appTop ≫ U.topIso.hom = Z.presheaf.map U.leTop.op := by
  rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← Functor.map_comp]
  exact congrArg Z.presheaf.map (Subsingleton.elim _ _)

private theorem morphismRestrict_appTop_comp_topIso {X₀ Y₀ : Scheme.{u}}
    (i : Y₀ ⟶ X₀) (U : X₀.Opens) :
    (i ∣_ U).appTop ≫ (i ⁻¹ᵁ U).topIso.hom = U.topIso.hom ≫ i.app U := by
  let V := i ⁻¹ᵁ U
  let h : op (U.ι ''ᵁ (⊤ : U.toScheme.Opens)) ⟶ op U :=
    (eqToHom U.ι_image_top.symm).op
  have hn := i.naturality h
  simp only [morphismRestrict_appTop, Scheme.Opens.topIso_hom, Category.assoc, ← Functor.map_comp]
  change i.app (U.ι ''ᵁ ⊤) ≫ Y₀.presheaf.map _ = X₀.presheaf.map h ≫ i.app U
  exact hn.symm

/-- The restriction of the coefficient localization on any affine open
is the corresponding localization of its section ring. -/
theorem pullbackLocalization_app_isLocalization (U : X.Opens) (hU : IsAffineOpen U) :
    letI : Algebra Γ(X, U) Γ(Y, (j) ⁻¹ᵁ U) := ((j).app U).hom.toAlgebra
    IsLocalization (M.map ((affineBaseSections A π).app (op U)).hom) Γ(Y, (j) ⁻¹ᵁ U) := by
  let V := (j) ⁻¹ᵁ U
  let a := (affineBaseSections A π).app (op U)
  let b := (j).app U
  let c := (affineBaseSections T s).app (op V)
  let t := CommRingCat.ofHom (algebraMap A T)
  have hSq : IsPullback (V.ι ≫ s) ((j) ∣_ U) g (U.ι ≫ π) :=
    (isPullback_morphismRestrict (j) U).flip.paste_horiz (IsPullback.of_hasPullback g π)
  let : IsAffine U.toScheme := hU
  have hΓ := isPushout_appTop_of_isPullback hSq
  have ha : (U.ι ≫ π).appTop ≫ U.topIso.hom =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom ≫ a := by
    rw [Scheme.Hom.comp_appTop, Category.assoc, affineOpen_ι_appTop_comp_topIso]
    change π.appTop ≫ X.presheaf.map U.leTop.op =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom ≫
        (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ π.appTop ≫ X.presheaf.map U.leTop.op
    rw [Iso.hom_inv_id_assoc]
  have hc : (V.ι ≫ s).appTop ≫ V.topIso.hom =
      (Scheme.ΓSpecIso (CommRingCat.of T)).hom ≫ c := by
    rw [Scheme.Hom.comp_appTop, Category.assoc, affineOpen_ι_appTop_comp_topIso]
    change (s).appTop ≫ (Y).presheaf.map V.leTop.op =
      (Scheme.ΓSpecIso (CommRingCat.of T)).hom ≫
        (Scheme.ΓSpecIso (CommRingCat.of T)).inv ≫ (s).appTop ≫ (Y).presheaf.map V.leTop.op
    rw [Iso.hom_inv_id_assoc]
  have hPush : IsPushout t a c b := hΓ.of_iso (Scheme.ΓSpecIso (CommRingCat.of A))
    (Scheme.ΓSpecIso (CommRingCat.of T)) U.topIso V.topIso
    (Scheme.ΓSpecIso_naturality t) ha hc (morphismRestrict_appTop_comp_topIso (j) U)
  let B := Γ(X, U)
  let D := Γ(Y, V)
  let : Algebra A B := a.hom.toAlgebra
  let : Algebra B D := b.hom.toAlgebra
  let : Algebra T D := c.hom.toAlgebra
  let : Algebra A D := (a ≫ b).hom.toAlgebra
  let : IsScalarTower A B D := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A T D := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom hPush.w.symm)
  let : Algebra.IsPushout A B T D := CommRingCat.isPushout_iff_isPushout.mp hPush.flip
  exact (Algebra.isLocalization_iff_isPushout M T).mpr inferInstance

end QtSelection.Geometry.Canonical
