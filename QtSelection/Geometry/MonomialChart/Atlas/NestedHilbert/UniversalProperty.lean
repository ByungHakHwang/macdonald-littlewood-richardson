import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.Global

/-!
# Affine universal property of the nested Hilbert incidence
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S] (n m : ℕ)

local notation "H" => nestedHilbertAmbient S n m

private theorem nestedHilbertIdeal_le_ker_iff_locally
    {X : Scheme.{u}} (f : X ⟶ H) :
    nestedHilbertIdeal S n m ≤ f.ker ↔
      ∀ (U : (H).affineOpens) (V : X.affineOpens), V.1 ≤ f ⁻¹ᵁ U.1 →
        (nestedHilbertSecondFamily S n m (V.2.fromSpec ≫ f)).ideal ≤
          (nestedHilbertFirstFamily S n m (V.2.fromSpec ≫ f)).ideal := by
  have hlocal (U : (H).affineOpens) (V : X.affineOpens) (i : V.1 ≤ f ⁻¹ᵁ U.1) :
      (nestedHilbertIdeal S n m).ideal U ≤ RingHom.ker (f.appLE U.1 V.1 i).hom ↔
        (nestedHilbertSecondFamily S n m (V.2.fromSpec ≫ f)).ideal ≤
          (nestedHilbertFirstFamily S n m (V.2.fromSpec ≫ f)).ideal := by
    have he : Spec.map (CommRingCat.ofHom (f.appLE U.1 V.1 i).hom) ≫ U.2.fromSpec =
        V.2.fromSpec ≫ f := IsAffineOpen.SpecMap_appLE_fromSpec f U.2 V.2 i
    rw [← he]
    exact nestedHilbertIdeal_le_ker_affineOpenMap_iff S n m U (f.appLE U.1 V.1 i).hom
  constructor
  · intro h U V i
    apply (hlocal U V i).mp
    intro s hs
    have hs' := RingHom.mem_ker.mp (f.ideal_ker_le U (h U hs))
    apply RingHom.mem_ker.mpr
    change (X.presheaf.map (homOfLE i).op).hom ((f.app U.1).hom s) = 0
    rw [hs', map_zero]
  · intro h
    apply Scheme.IdealSheafData.le_ofIdeals_iff.mpr
    intro U s hs
    apply RingHom.mem_ker.mpr
    apply X.IsSheaf.section_ext
    intro x hx
    obtain ⟨V, hV, hxV, i⟩ := exists_isAffineOpen_mem_and_subset hx
    refine ⟨V, i, hxV, ?_⟩
    have hs' := RingHom.mem_ker.mp ((hlocal U ⟨V, hV⟩ i).mpr (h U ⟨V, hV⟩ i) hs)
    change (X.presheaf.map (homOfLE i).op).hom ((f.app U.1).hom s) =
      (X.presheaf.map (homOfLE i).op).hom 0
    rw [map_zero]
    exact hs'

variable {R : Type u} [CommRing R]

private abbrev specRestriction (V : (Spec (CommRingCat.of R)).affineOpens) :
    R →+* Γ(Spec (CommRingCat.of R), V.1) :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
    (Spec (CommRingCat.of R)).presheaf.map (homOfLE le_top).op).hom

private theorem specMap_specRestriction (V : (Spec (CommRingCat.of R)).affineOpens) :
    Spec.map (CommRingCat.ofHom (specRestriction V)) = V.2.fromSpec := by
  change Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
    (Spec (CommRingCat.of R)).presheaf.map (homOfLE le_top).op) = V.2.fromSpec
  rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
  exact (isAffineOpen_top _).map_fromSpec V.2 (homOfLE le_top).op

/-- Pulling the incidence ideal back to an affine test scheme gives zero
precisely when the two affine families are nested. -/
theorem nestedHilbertIdeal_le_ker_iff_contains
    (f : Spec (CommRingCat.of R) ⟶ H) :
    nestedHilbertIdeal S n m ≤ f.ker ↔
      (nestedHilbertSecondFamily S n m f).ideal ≤ (nestedHilbertFirstFamily S n m f).ideal := by
  let X := Spec (CommRingCat.of R)
  let F := nestedHilbertFirstFamily S n m f
  let G := nestedHilbertSecondFamily S n m f
  have hlocal (V : (Spec (CommRingCat.of R)).affineOpens) :
      F.containmentIdeal G ≤ RingHom.ker (specRestriction V) ↔
        (nestedHilbertSecondFamily S n m
          (R := Γ(Spec (CommRingCat.of R), V.1)) (V.2.fromSpec ≫ f)).ideal ≤
          (nestedHilbertFirstFamily S n m
            (R := Γ(Spec (CommRingCat.of R), V.1)) (V.2.fromSpec ≫ f)).ideal := by
    have hF := nestedHilbertFirstFamily_baseChange S n m f (specRestriction V)
    have hG := nestedHilbertSecondFamily_baseChange S n m f (specRestriction V)
    rw [specMap_specRestriction V] at hF hG
    refine (AffineFamily.containmentIdeal_le_ker_iff F G (specRestriction V)).trans ?_
    exact ⟨
      fun h => (le_of_eq (congrArg AffineFamily.ideal hG)).trans
        (h.trans (le_of_eq (congrArg AffineFamily.ideal hF.symm))),
      fun h => (le_of_eq (congrArg AffineFamily.ideal hG.symm)).trans
        (h.trans (le_of_eq (congrArg AffineFamily.ideal hF)))⟩
  have hglobal : F.containmentIdeal G ≤ ⊥ ↔ G.ideal ≤ F.ideal := by
    have hid : RingHom.ker (RingHom.id R) = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot _).mp fun _ _ h => h
    simpa only [AffineFamily.baseChange_id, hid] using
      AffineFamily.containmentIdeal_le_ker_iff F G (RingHom.id R)
  rw [nestedHilbertIdeal_le_ker_iff_locally]
  change _ ↔ G.ideal ≤ F.ideal
  rw [← hglobal]
  constructor
  · intro h s hs
    have hzero : (Scheme.ΓSpecIso (CommRingCat.of R)).inv s = 0 := by
      apply X.IsSheaf.section_ext
      intro x _
      obtain ⟨U, hU, hxU, _⟩ :=
        exists_isAffineOpen_mem_and_subset (show f x ∈ (⊤ : (H).Opens) from trivial)
      have hx : x ∈ f ⁻¹ᵁ U := hxU
      obtain ⟨V, hV, hxV, i⟩ := exists_isAffineOpen_mem_and_subset hx
      refine ⟨V, le_top, hxV, ?_⟩
      have hs' := RingHom.mem_ker.mp ((hlocal ⟨V, hV⟩).mpr (h ⟨U, hU⟩ ⟨V, hV⟩ i) hs)
      change specRestriction ⟨V, hV⟩ s =
        (X.presheaf.map (homOfLE le_top).op).hom 0
      rw [map_zero]
      exact hs'
    apply (Ideal.mem_bot).mpr
    exact ((Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv.injective)
      (by rw [map_zero]; exact hzero)
  · intro h U V _
    exact (hlocal V).mp (h.trans bot_le)

/-- An affine morphism to the relative product has a unique lift to the
nested incidence exactly when its pair of ideals is nested. -/
theorem nestedHilbert_existsUnique_affine_lift_iff
    (f : Spec (CommRingCat.of R) ⟶ H) :
    (∃! g : Spec (CommRingCat.of R) ⟶ nestedHilbertScheme S n m,
      g ≫ nestedHilbertInclusion S n m = f) ↔
        (nestedHilbertSecondFamily S n m f).ideal ≤ (nestedHilbertFirstFamily S n m f).ideal := by
  rw [← nestedHilbertIdeal_le_ker_iff_contains]
  constructor
  · rintro ⟨g, rfl, _⟩
    rw [← nestedHilbertInclusion_ker]
    exact g.le_ker_comp _
  · intro h
    rw [← nestedHilbertInclusion_ker] at h
    refine ⟨IsClosedImmersion.lift (nestedHilbertInclusion S n m) f h, by simp, ?_⟩
    intro g hg
    apply (cancel_mono (nestedHilbertInclusion S n m)).mp
    exact hg.trans (IsClosedImmersion.lift_fac _ _ _).symm

end QtSelection.Geometry.MonomialChart.Atlas
