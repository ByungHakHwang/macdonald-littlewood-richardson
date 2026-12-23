import QtSelection.Geometry.Cohomology.FlatStructureHigherImage
import QtSelection.Geometry.Cohomology.StructureComparisonLocal

/-!
# Flat base change of an isomorphic derived structure comparison
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Cohomology

universe u

variable {X Y S T : Scheme.{u}}

/-- The acyclic structure comparison of a proper morphism over a locally
Noetherian base is preserved by flat base change. -/
theorem structureComparisonIsIso_of_flat_baseChange
    {f : T ⟶ S} {g : Y ⟶ X} {iX : X ⟶ S} {iY : Y ⟶ T}
    (H : IsPullback g iY iX f) [Flat f] [IsProper iX] [IsLocallyNoetherian S]
    (hX : StructureComparisonIsIso iX) : StructureComparisonIsIso iY := by
  let : HasDerivedCategory.{u + 1} X.Modules := HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} Y.Modules := HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} S.Modules := HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} T.Modules := HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} (AddCommGrpCat.{u}) := HasDerivedCategory.standard _
  have : IsIso (structurePushforwardComparisonPlus iX) := hX
  change IsIso (structurePushforwardComparisonPlus iY)
  apply isIso_structurePushforwardComparisonPlus_of_higherVanishing iY
  · apply isIso_structureUnit_of_cofinal_appIso iY
    intro U' t ht
    obtain ⟨U, V, hU, hV, htV, hVU', a, b, hFlat, hP⟩ :=
      exists_affine_flat_baseChange_chart H U' t ht
    refine ⟨V, htV, hVU', (isIso_morphismRestrict_appTop_iff iY V).mp ?_⟩
    let : IsAffine (U : Scheme) := hU
    let : IsAffine (V : Scheme) := hV
    let : IsProper (iX ∣_ U) := MorphismProperty.of_isPullback (P := @IsProper)
      (isPullback_morphismRestrict iX U).flip ‹IsProper iX›
    let : CompactSpace (iX ⁻¹ᵁ U : Scheme) := QuasiCompact.compactSpace_of_compactSpace (iX ∣_ U)
    let : (iX ⁻¹ᵁ U : Scheme).IsSeparated := ⟨by
      rw [← terminal.comp_from (iX ∣_ U)]
      infer_instance⟩
    have hUiso := isIso_app_of_isIso_structurePushforwardComparisonPlus iX U
    let : IsIso (iX ∣_ U).appTop := (isIso_morphismRestrict_appTop_iff iX U).mpr hUiso
    exact isIso_appTop_of_flat_baseChange hP
  · exact isZero_structureHigherDirectImage_of_flat_baseChange H

end QtSelection.Geometry.Cohomology
