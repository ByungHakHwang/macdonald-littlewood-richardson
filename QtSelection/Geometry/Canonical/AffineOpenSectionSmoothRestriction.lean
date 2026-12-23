import QtSelection.Geometry.Canonical.AffineLocalizationFormalSmooth

/-!
# Formal smoothness under arbitrary affine restriction
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u


/-- A restriction between two affine opens is smooth on the actual section
rings, by smoothness of the identity morphism. -/
theorem affineOpenSectionRestriction_smooth {X : Scheme.{u}} {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    (X.presheaf.map (homOfLE h).op).hom.Smooth := by
  let h' : V ≤ (𝟙 X) ⁻¹ᵁ U := by simpa using h
  let b := X.presheaf.map (homOfLE h).op
  have he : Scheme.Hom.appLE (𝟙 X) U V h' = b := by
    calc
      _ = Scheme.Hom.app (𝟙 X) U ≫ b := rfl
      _ = 𝟙 Γ(X, U) ≫ b := congrArg (fun c : Γ(X, U) ⟶ Γ(X, U) ↦ c ≫ b) (Scheme.Hom.id_app U)
      _ = _ := Category.id_comp _
  exact (congrArg (fun c ↦ c.hom.Smooth) he).mp (Scheme.Hom.smooth_appLE (𝟙 X) hU hV h')

/-- A formally smooth structural section map stays formally smooth on any
affine subopen of its domain. -/
theorem affineBaseSections_formallySmooth_of_le
    (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (hf : ((affineBaseSections K f).app (op U)).hom.FormallySmooth) :
    ((affineBaseSections K f).app (op V)).hom.FormallySmooth := by
  let l : op U ⟶ op V := (homOfLE h).op
  have he : (affineBaseSections K f).app (op V) =
      (affineBaseSections K f).app (op U) ≫ X.presheaf.map l := by
    have hn := (affineBaseSections K f).naturality l
    rw [Functor.const_obj_map] at hn
    exact (Category.id_comp ((affineBaseSections K f).app (op V))).symm.trans hn
  exact (congrArg (fun c ↦ c.hom.FormallySmooth) he).mpr
    (hf.comp (affineOpenSectionRestriction_smooth hU hV h).formallySmooth)

/-- Formal smoothness of a structural section map is preserved when
transported to its inverse image under a scheme isomorphism. -/
theorem affineBaseSections_formallySmooth_of_isIso_inverseImage
    (K : Type u) [CommRing K] {X Y : Scheme.{u}} (i : X ⟶ Y) [IsIso i]
    (f : Y ⟶ Spec (CommRingCat.of K)) (U : Y.Opens)
    (h : ((affineBaseSections K f).app (op U)).hom.FormallySmooth) :
    ((affineBaseSections K (i ≫ f)).app (op (i ⁻¹ᵁ U))).hom.FormallySmooth := by
  have hi : (i.app U).hom.FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso (i.app U))
  exact (congrArg (fun c ↦ c.hom.FormallySmooth) (affineBaseSections_comp_schemeApp K i f U)).mpr
    (h.comp hi)

end QtSelection.Geometry.Canonical
