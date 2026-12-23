import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Character.HaimanFerrersProjective
import QtSelection.Geometry.Cohomology.AffinePushforwardCohomology

/-!
# Cohomology of the projective direct image in the localized Haiman diagram
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open SheafOfModules

namespace QtSelection.Geometry.Character

open Cohomology MonomialChart.Atlas MonomialChart.Representable

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false
set_option hygiene false
local notation "A" => CoordinateRing K (ferrersWords E)
local notation "Y" => haimanFerrersOrdered K E T
local notation "N" => haimanFerrersOrdinary K E T
local notation "p" => haimanFerrersToOrdinary K E T
local notation "j" => haimanFerrersOrdinaryToProjective K E T
local notation "P" => Canonical.projectiveSpace T (k + 1)
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K]
  {k : ℕ} (E : FerrersIndex.{u} ((k + 1) + 1))
  (T : Type u) [CommRing T] [Algebra K T]
  [Algebra (CoordinateRing K (ferrersWords E)) T]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) T]

/-- The actual projective module whose derived dual is used in the
Haiman induction, obtained by the indicated two ordinary direct images. -/
abbrev haimanFerrersProjectiveDirectImage : (P).Modules :=
  (Scheme.Modules.pushforward j).obj ((Scheme.Modules.pushforward p).obj (structureModule Y))

/-- The closed projective immersion and the finite ordering projection
both preserve cohomology under ordinary pushforward. -/
def haimanFerrersProjectiveDirectImageHgroupIso (i : ℕ) :
    Hgroup (P).ringCatSheaf ⊤ i (haimanFerrersProjectiveDirectImage K E T) ≅
      Hgroup (Y).ringCatSheaf ⊤ i (structureModule Y) := by
  let π := Canonical.projectiveSpaceToSpec T (k + 1)
  let : CompactSpace (P) := QuasiCompact.compactSpace_of_compactSpace π
  let : (P).IsSeparated := ⟨by rw [← terminal.comp_from π]; infer_instance⟩
  let : CompactSpace (N) := QuasiCompact.compactSpace_of_compactSpace (j ≫ π)
  let : (N).IsSeparated := ⟨by rw [← terminal.comp_from (j ≫ π)]; infer_instance⟩
  let : (structureModule Y).IsQuasicoherent := structureUnit_isQuasicoherent Y
  let M := (Scheme.Modules.pushforward p).obj (structureModule Y)
  let : M.IsQuasicoherent := Canonical.isQuasicoherent_affinePushforward p _
  exact affinePushforwardCohomologyIso j M i ≪≫ affinePushforwardCohomologyIso p (structureModule Y) i

/-- The projective module of the localized Haiman diagram has zero higher
cohomology under the canonical ordered nested structure comparison. -/
theorem haimanFerrers_isZero_positiveProjectiveDirectImageHgroup [Flat (Spec.algebraMap A T)]
    (h : StructureComparisonIsIso (orderedNestedFirstToLarge K k)) {i : ℕ} (hi : 0 < i) :
    IsZero (Hgroup (P).ringCatSheaf ⊤ i (haimanFerrersProjectiveDirectImage K E T)) :=
  (haimanFerrers_isZero_positiveStructureHgroup K E T h i hi).of_iso
    (haimanFerrersProjectiveDirectImageHgroupIso K E T i)

end QtSelection.Geometry.Character
