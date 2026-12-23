import QtSelection.Geometry.Cohomology.DerivedRestrictionComparison
import QtSelection.Geometry.Cohomology.StructureComparisonComposition
import QtSelection.Geometry.Cohomology.AffineCoverBound

/-!
# Local descent of the structure comparison
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace QtSelection.Geometry.Cohomology

universe u

variable {X Y : Scheme.{u}}

/-- The canonical comparison of the structure module with the derived
pushforward of the source structure module is an isomorphism. -/
def StructureComparisonIsIso (f : Y ⟶ X) : Prop :=
  letI : HasDerivedCategory.{u + 1} Y.Modules := HasDerivedCategory.standard _
  letI : HasDerivedCategory.{u + 1} X.Modules := HasDerivedCategory.standard _
  IsIso (structurePushforwardComparisonPlus f)

/-- The top section map of an open restriction differs from the section
map on that open by the canonical ring isomorphisms. -/
theorem isIso_morphismRestrict_appTop_iff (f : Y ⟶ X) (U : X.Opens) :
    IsIso (f ∣_ U).appTop ↔ IsIso (f.app U) := by
  have h := isIso_comp_right_iff (f.app (U.ι ''ᵁ ⊤))
    (Y.presheaf.map (eqToHom (image_morphismRestrict_preimage f U ⊤)).op)
  rw [← morphismRestrict_appTop f U] at h
  exact h.trans (congrArg (fun W : X.Opens ↦ IsIso (f.app W)) U.ι_image_top).to_iff

/-- An isomorphism of the derived structure comparison forces vanishing
of all positive structure direct images. -/
theorem isZero_structureHigherDirectImage_of_structureComparisonIsIso
    (f : Y ⟶ X) (h : StructureComparisonIsIso f) (i : ℕ) (hi : 0 < i) :
    IsZero (((Scheme.Modules.pushforward f).rightDerived i).obj (structureModule Y)) := by
  let : HasDerivedCategory.{u + 1} Y.Modules := HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} X.Modules := HasDerivedCategory.standard _
  let H := DerivedCategory.homologyFunctor X.Modules (i : ℤ)
  let I := injectiveResolution (structureModule Y)
  let e := H.mapIso (structureDirectImagePlusIso f I) ≪≫ structureDirectImageHomologyIso f I i
  let φ := structurePushforwardComparisonPlus f
  have : IsIso φ := h
  let a := DerivedCategory.Plus.ι.mapIso (asIso φ)
  have hX := (isZero_single_obj_homology (ComplexShape.up ℤ) 0 (structureModule X) (i : ℤ)
    (by omega)).of_iso ((DerivedCategory.homologyFunctorFactors X.Modules (i : ℤ)).app _)
  exact hX.of_iso (H.mapIso a ≪≫ e).symm

/-- A canonical structure comparison which is an isomorphism on an
open neighborhood of every point is an isomorphism. -/
theorem structureComparisonIsIso_of_neighborhoods (f : Y ⟶ X)
    (h : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
      StructureComparisonIsIso (f ∣_ V)) :
    StructureComparisonIsIso f := by
  let : HasDerivedCategory.{u + 1} Y.Modules := HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} X.Modules := HasDerivedCategory.standard _
  change IsIso (structurePushforwardComparisonPlus f)
  apply isIso_structurePushforwardComparisonPlus_of_higherVanishing f
  · apply isIso_structureUnit_of_cofinal_appIso f
    intro U x hx
    obtain ⟨V, hxV, hV⟩ := h x
    let : HasDerivedCategory.{u + 1} (f ⁻¹ᵁ V).toScheme.Modules := HasDerivedCategory.standard _
    let : HasDerivedCategory.{u + 1} V.toScheme.Modules := HasDerivedCategory.standard _
    have : IsIso (structurePushforwardComparisonPlus (f ∣_ V)) := hV
    let W := V.ι ⁻¹ᵁ U
    have hW := isIso_app_of_isIso_structurePushforwardComparisonPlus (f ∣_ V) W
    rw [morphismRestrict_app f V W] at hW
    have hApp := (isIso_comp_right_iff (f.app (V.ι ''ᵁ W))
      (Y.presheaf.map (eqToHom (image_morphismRestrict_preimage f V W)).op)).mp hW
    refine ⟨V.ι ''ᵁ W, ⟨⟨x, hxV⟩, hx, rfl⟩, ?_, hApp⟩
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
    exact inf_le_right
  · intro i hi
    apply isZero_structureHigherDirectImage_of_local f i
    intro x
    obtain ⟨V, hxV, hV⟩ := h x
    exact ⟨V, hxV, isZero_structureHigherDirectImage_of_structureComparisonIsIso (f ∣_ V) hV i hi⟩

/-- An isomorphism of schemes has the structure comparison property. -/
theorem structureComparisonIsIso_of_isIso (f : Y ⟶ X) [IsIso f] : StructureComparisonIsIso f := by
  let : HasDerivedCategory.{u + 1} Y.Modules := HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} X.Modules := HasDerivedCategory.standard _
  change IsIso (structurePushforwardComparisonPlus f)
  apply isIso_structurePushforwardComparisonPlus_of_higherVanishing f
  · exact isIso_structureUnit_of_cofinal_appIso f (fun U x hx ↦ ⟨U, hx, le_rfl, inferInstance⟩)
  · intro n hn
    apply isZero_rightDerivedPushforward_of_affineSectionVanishing f (structureModule Y) n
    intro U hU
    exact isZero_structureHgroup_of_isAffineOpen (f ⁻¹ᵁ U) (hU.preimage f) n hn

/-- The structure comparison property is stable under composition. -/
theorem structureComparisonIsIso_comp {Z : Scheme.{u}} (f : Y ⟶ X) (g : X ⟶ Z)
    (hf : StructureComparisonIsIso f) (hg : StructureComparisonIsIso g) :
    StructureComparisonIsIso (f ≫ g) := by
  let : HasDerivedCategory.{u + 1} Y.Modules := HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} X.Modules := HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} Z.Modules := HasDerivedCategory.standard _
  have : IsIso (structurePushforwardComparisonPlus f) := hf
  have : IsIso (structurePushforwardComparisonPlus g) := hg
  exact isIso_structurePushforwardComparisonPlus_comp f g

/-- The structure comparison property is invariant under an isomorphism of maps. -/
theorem structureComparisonIsIso_of_arrowIso {X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : Y' ⟶ X'}
    (e : Arrow.mk f ≅ Arrow.mk g) (hg : StructureComparisonIsIso g) :
    StructureComparisonIsIso f := by
  let a : Y ≅ Y' := (Arrow.leftFunc : Arrow Scheme ⥤ Scheme).mapIso e
  let b : X ≅ X' := (Arrow.rightFunc : Arrow Scheme ⥤ Scheme).mapIso e
  have h : a.hom ≫ g ≫ b.inv = f := by
    have hw : a.hom ≫ g = f ≫ b.hom := Arrow.w e.hom
    rw [← Category.assoc, hw, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact h ▸ structureComparisonIsIso_comp a.hom (g ≫ b.inv)
    (structureComparisonIsIso_of_isIso a.hom)
    (structureComparisonIsIso_comp g b.inv hg (structureComparisonIsIso_of_isIso b.inv))

end QtSelection.Geometry.Cohomology
