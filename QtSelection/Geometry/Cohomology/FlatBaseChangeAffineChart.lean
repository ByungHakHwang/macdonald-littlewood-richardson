import QtSelection.Geometry.Cohomology.FlatCechBaseChange

/-!
# Affine charts of a flat base-change square
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace QtSelection.Geometry.Cohomology

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Around each point of the new base, the restricted comparison is a
flat base change between affine base schemes. -/
theorem exists_affine_flat_baseChange_chart {X Y S T : Scheme.{u}}
    {f : T ⟶ S} {g : Y ⟶ X} {iX : X ⟶ S} {iY : Y ⟶ T} [Flat f]
    (H : IsPullback g iY iX f) (U' : T.Opens) (t : T) (ht : t ∈ U') :
    ∃ (U : S.Opens) (V : T.Opens), IsAffineOpen U ∧ IsAffineOpen V ∧ t ∈ V ∧ V ≤ U' ∧
      ∃ (a : (V : Scheme) ⟶ (U : Scheme))
        (b : (iY ⁻¹ᵁ V : Scheme) ⟶ (iX ⁻¹ᵁ U : Scheme)),
        Flat a ∧ IsPullback b (iY ∣_ V) (iX ∣_ U) a := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hu, _⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (show f t ∈ (⊤ : S.Opens) from trivial) isOpen_univ
  change IsAffineOpen U at hU
  have ht' : t ∈ U' ⊓ f ⁻¹ᵁ U := ⟨ht, hu⟩
  obtain ⟨_, ⟨V, hV, rfl⟩, htv, hVU⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open ht' (U' ⊓ f ⁻¹ᵁ U).isOpen
  change IsAffineOpen V at hV
  let a₀ : (V : Scheme) ⟶ (f ⁻¹ᵁ U : Scheme) := T.homOfLE (hVU.trans inf_le_right)
  let a := a₀ ≫ f ∣_ U
  let v : (iY ⁻¹ᵁ V : Scheme) ⟶ Y := (iY ⁻¹ᵁ V).ι
  have hbRange : Set.range (v ≫ g) ⊆ Set.range (iX ⁻¹ᵁ U).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    change iX (g (v x)) ∈ U
    have hx := congrArg (fun p : Y ⟶ S ↦ p (v x)) H.w
    change iX (g (v x)) = f (iY (v x)) at hx
    rw [hx]
    have hix : iY (v x) ∈ V := x.property
    exact (hVU hix).2
  let b := IsOpenImmersion.lift (iX ⁻¹ᵁ U).ι (v ≫ g) hbRange
  have hb : b ≫ (iX ⁻¹ᵁ U).ι = v ≫ g := IsOpenImmersion.lift_fac _ _ _
  have ha : a ≫ (Scheme.Opens.ι U) = (Scheme.Opens.ι V) ≫ f := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  refine ⟨U, V, hU, hV, htv, hVU.trans inf_le_left, a, b, ?_, ?_⟩
  · let : IsOpenImmersion a₀ := inferInstance
    let : Flat (f ∣_ U) := MorphismProperty.of_isPullback (P := @Flat)
      (isPullback_morphismRestrict f U).flip ‹Flat f›
    exact Flat.comp a₀ (f ∣_ U)
  · apply IsPullback.of_right
    · rw [hb, ha]
      exact (isPullback_morphismRestrict iY V).flip.paste_horiz H
    · apply (cancel_mono (Scheme.Opens.ι U)).mp
      rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hb,
        Category.assoc, Category.assoc, H.w, ← Category.assoc, ← morphismRestrict_ι,
        Category.assoc, ha]
    · exact (isPullback_morphismRestrict iX U).flip

end QtSelection.Geometry.Cohomology
