import QtSelection.Geometry.Cohomology.FlatBaseChangeAffineChart
import QtSelection.Geometry.Cohomology.FlasqueSectionComparison
import QtSelection.Geometry.Cohomology.OpenRestrictionSections
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Structure direct image vanishing under flat base change

The positive-degree calculation is local on the new base. On affine
charts it reduces to flat extension of a finite affine Čech complex.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Cohomology.Basis

namespace QtSelection.Geometry.Cohomology

universe u z

variable {X Y S T : Scheme.{u}}

/-- For the structure sheaf, cohomology on an open agrees with global
cohomology on its open subscheme. -/
def structureHgroupOpenIso (U : X.Opens) (n : ℕ) :
    Hgroup U.toScheme.ringCatSheaf ⊤ n (structureModule U.toScheme) ≅
      Hgroup X.ringCatSheaf U n (structureModule X) := by
  let E := secF U.toScheme.ringCatSheaf ⊤
  let : E.Additive := secFAdditive U.toScheme.ringCatSheaf ⊤
  have e := hgroupOpenRestrictionIso U.ι (structureModule X) ⊤ n
  rw [Scheme.Opens.ι_image_top] at e
  exact (E.rightDerived n).mapIso (Scheme.Modules.restrictUnitIso U.ι).symm ≪≫ e

/-- Positive structure direct images vanish after a flat base change of a
proper morphism whose derived structure comparison is an isomorphism. -/
theorem isZero_structureHigherDirectImage_of_flat_baseChange
    [HasDerivedCategory.{z} X.Modules] [HasDerivedCategory.{z} S.Modules]
    [HasDerivedCategory.{z} (AddCommGrpCat.{u})]
    {f : T ⟶ S} {g : Y ⟶ X} {iX : X ⟶ S} {iY : Y ⟶ T}
    (H : IsPullback g iY iX f) [Flat f] [IsProper iX] [IsLocallyNoetherian S]
    [IsIso (structurePushforwardComparisonPlus iX)] (i : ℕ) (hi : 0 < i) :
    IsZero (((Scheme.Modules.pushforward iY).rightDerived i).obj (structureModule Y)) := by
  apply isZero_rightDerivedPushforward_of_localSectionVanishing iY (structureModule Y) i
  intro B y hy
  obtain ⟨U, V, hU, hV, hyV, hVB, a, b, hFlat, hP⟩ :=
    exists_affine_flat_baseChange_chart H B y hy
  refine ⟨V, hVB, hyV, ?_⟩
  let : IsAffine (U : Scheme) := hU
  let : IsAffine (V : Scheme) := hV
  let : IsProper (iX ∣_ U) := MorphismProperty.of_isPullback (P := @IsProper)
    (isPullback_morphismRestrict iX U).flip ‹IsProper iX›
  let : IsNoetherian (iX ⁻¹ᵁ U : Scheme) := (AlgebraicGeometry.isNoetherian_iff _).2
    ⟨LocallyOfFiniteType.isLocallyNoetherian (iX ∣_ U),
      QuasiCompact.compactSpace_of_compactSpace (iX ∣_ U)⟩
  let : (iX ⁻¹ᵁ U : Scheme).IsSeparated := ⟨by
    rw [← terminal.comp_from (iX ∣_ U)]
    infer_instance⟩
  have hPos (j : ℕ) (hj : 0 < j) :
      IsZero (Hgroup (iX ⁻¹ᵁ U : Scheme).ringCatSheaf ⊤ j (structureModule (iX ⁻¹ᵁ U))) :=
    (isZero_structureHgroup_preimage_of_isIso_structurePushforwardComparisonPlus iX U hU j hj).of_iso
      (structureHgroupOpenIso (iX ⁻¹ᵁ U) j)
  have hY := isZero_structureHgroup_of_affine_flat_baseChange hP hPos i hi
  exact hY.of_iso (structureHgroupOpenIso (iY ⁻¹ᵁ V) i).symm

end QtSelection.Geometry.Cohomology
