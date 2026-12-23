import QtSelection.Geometry.MonomialChart.Atlas.PrincipalOpen
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Stalks after localization of a scheme's affine base

On an affine open the base change is the spectrum of the localization at
the image submonoid. These affine opens identify the actual stalk maps.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry

universe u

set_option backward.isDefEq.respectTransparency false

private theorem isIso_spec_algebraMap_stalkMap_of_isLocalization
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B] (x : Spec (CommRingCat.of B)) :
    IsIso ((Spec.algebraMap A B).stalkMap x) := by
  let e : B ≃ₐ[A] Localization M := IsLocalization.algEquiv M B (Localization M)
  let i := Scheme.Spec.mapIso e.symm.toRingEquiv.toCommRingCatIso.op
  have hi : i.hom ≫ Spec.algebraMap A (Localization M) = Spec.algebraMap A B := by
    exact spec_algHom_comp_algebraMap e.symm.toAlgHom
  rw [← hi, Scheme.Hom.stalkMap_comp]
  have : IsIso ((Spec.algebraMap A (Localization M)).stalkMap (i.hom x)) :=
    isIso_specMap_stalkMap_localization (CommRingCat.of A) M (i.hom x)
  infer_instance

/-- Changing an affine base by a localization induces isomorphisms on all
stalks of the pulled-back scheme. -/
theorem isIso_stalkMap_pullback_localization
    {A : Type u} [CommRing A] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (CommRingCat.of A)) (M : Submonoid A)
    (x : (pullback (Spec.algebraMap A (Localization M)) π : Scheme.{u})) :
    IsIso ((pullback.snd (Spec.algebraMap A (Localization M)) π).stalkMap x) := by
  let T := Localization M
  let g := Spec.algebraMap A T
  let q := pullback.snd g π
  let s := pullback.fst g π
  obtain ⟨B, c, hc, hcx, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (X := Y) (U := ⊤) (x := q x) trivial
  let : IsOpenImmersion c := hc
  let : Algebra A B := (Spec.preimage (c ≫ π)).hom.toAlgebra
  have hπ : c ≫ π = Spec.algebraMap A B := (Spec.map_preimage _).symm
  let j := pullback.snd c q
  let p := pullback.fst c q
  let D := B ⊗[A] T
  have hOuter : IsPullback (j ≫ s) p g (Spec.algebraMap A B) := by
    rw [← hπ]
    exact (IsPullback.of_hasPullback c q).flip.paste_horiz (IsPullback.of_hasPullback g π)
  have hAffine : IsPullback (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := T)).toRingHom))
      (Spec.algebraMap B D) g (Spec.algebraMap A B) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A B T)).flip
  let e := hAffine.isoIsPullback _ _ hOuter
  let u := e.hom ≫ j
  change IsIso (q.stalkMap x)
  have hxj : x ∈ Set.range j := by
    rw [IsOpenImmersion.range_pullbackSnd c q]
    exact hcx
  obtain ⟨y, rfl⟩ := hxj
  obtain ⟨z, rfl⟩ := e.hom.homeomorph.surjective y
  have hu : u ≫ q = Spec.algebraMap B D ≫ c := by
    rw [Category.assoc, ← pullback.condition (f := c) (g := q), ← Category.assoc,
        hAffine.isoIsPullback_hom_snd _ _ hOuter]
  have : IsLocalization (Algebra.algebraMapSubmonoid B M) D :=
    inferInstanceAs (IsLocalization (Algebra.algebraMapSubmonoid B M) (B ⊗[A] T))
  have : IsIso ((Spec.algebraMap B D).stalkMap z) :=
    isIso_spec_algebraMap_stalkMap_of_isLocalization (Algebra.algebraMapSubmonoid B M) z
  have : IsIso ((u ≫ q).stalkMap z) := by
    rw [hu, Scheme.Hom.stalkMap_comp]
    infer_instance
  rw [Scheme.Hom.stalkMap_comp] at this
  have : IsOpenImmersion u := inferInstanceAs (IsOpenImmersion (e.hom ≫ pullback.snd c q))
  exact IsIso.of_isIso_comp_right (q.stalkMap (u z)) (u.stalkMap z)

end QtSelection.Geometry
