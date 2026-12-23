import QtSelection.Geometry.Cohomology.OpenSupportDepth
import QtSelection.Geometry.Cohomology.OpenSupportImageTriangle
import QtSelection.Geometry.Cohomology.StructureComparisonLocal
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.LengthThreeExceptionalSource
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.LengthThreeFiniteOpenIso
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.LengthThreeHigherDirectImage
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.LengthThreeTargetDepth
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedRawReducedGlobal
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.LengthTwo

/-!
# The structure comparison in larger lengths two and three
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QtSelection.Geometry.Cohomology

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u


variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]

/-- In length two the comparison follows from the actual projection isomorphism. -/
theorem orderedNestedLengthTwo_structureComparisonIsIso :
    StructureComparisonIsIso (orderedNestedFirstToLarge K 0) := by
  let h : IsIso (orderedNestedFirstToLarge K 0) := orderedNestedFirstToLarge_lengthTwo_isIso K
  exact structureComparisonIsIso_of_isIso _

local notation "X" => isospectralHilbertScheme K (Nat.succ_pos 2)
local notation "Y" => orderedNestedFirstScheme K 1
local notation "g" => orderedNestedFirstToLarge K 1
local notation "U" => orderedNestedLengthThreeFiniteOpen K
local notation "V" => (g ⁻¹ᵁ U)

/-- The length-three structure comparison is an isomorphism. The exceptional
locus and its inverse image have enough codimension for restriction to the
finite-fibre open to detect the full comparison. -/
theorem orderedNestedLengthThree_structureComparisonIsIso :
    StructureComparisonIsIso g := by
  let hF : Flat (isospectralToHilbert K (Nat.succ_pos 1)) := lengthTwoIsospectralToHilbert_flat K
  let hY : Flat (orderedNestedFirstToNested K 1) := orderedNestedFirstToNested_flat_of_smaller_flat K 1
  let hNoeth : IsLocallyNoetherian X :=
    LocallyOfFiniteType.isLocallyNoetherian (isospectralToBase K (Nat.succ_pos 2))
  let hIso : IsIso (g ∣_ U) := orderedNestedLengthThreeFiniteOpen_isIso K
  let hD₁ : HasDerivedCategory.{u + 1} (X).Modules := HasDerivedCategory.standard _
  let hD₂ : HasDerivedCategory.{u + 1} (Y).Modules := HasDerivedCategory.standard _
  let hD₃ : HasDerivedCategory.{u + 1} (U).toScheme.Modules := HasDerivedCategory.standard _
  let hD₄ : HasDerivedCategory.{u + 1} (V).toScheme.Modules := HasDerivedCategory.standard _
  change IsIso (structurePushforwardComparisonPlus g)
  have hDimX : topologicalKrullDim ((U : Set X)ᶜ : Set X) ≤ (3 : WithBot ℕ∞) :=
    (orderedNestedLengthThreeExceptionalTarget_topologicalKrullDim_le K).trans (by norm_num)
  have hX (x : X) (hx : x ∉ U) :
      (3 : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of ((X).presheaf.stalk x) ((X).presheaf.stalk x)) :=
    lengthThreeIsospectral_stalk_depth_ge_three_of_closed_dimension K _ (U).isOpen.isClosed_compl hDimX x hx
  have hDimY : topologicalKrullDim ((V : Set Y)ᶜ : Set Y) ≤ (3 : WithBot ℕ∞) :=
    orderedNestedLengthThreeExceptionalSourceClosed_topologicalKrullDim_le K
  have hy (y : Y) (hy : y ∉ V) :
      (3 : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of ((Y).presheaf.stalk y) ((Y).presheaf.stalk y)) :=
    orderedNestedLengthThree_stalk_depth_ge_three_of_closed_dimension K _
      (V).isOpen.isClosed_compl hDimY y hy
  obtain ⟨S, a, c, ha, hS⟩ := exists_openSupportTriangle_of_stalk_depth U 3 (by omega) hX
  obtain ⟨T, b, e, hb, hT⟩ := exists_openSupportTriangle_of_stalk_depth V 3 (by omega) hy
  obtain ⟨e', hb'⟩ := exists_derivedOpenSupportPushforwardTriangle g U b e hb
  let G := (Scheme.Modules.pushforward g).rightDerivedFunctorPlus
  let hSbound : S.IsGE (((1 : ℕ) : ℤ) + 2) := hS
  let hTbound : (G.obj T).IsGE (((1 : ℕ) : ℤ) + 2) :=
    rightDerivedFunctorPlus_isGE (Scheme.Modules.pushforward g) T (3 : ℤ)
  let hComp : IsIso (structurePushforwardComparisonPlus (g ∣_ U)) :=
    structureComparisonIsIso_of_isIso (g ∣_ U)
  let hOpen : IsIso ((Scheme.Modules.restrictFunctor (U).ι).rightDerivedFunctorPlus.map
      (structurePushforwardComparisonPlus g)) :=
    isIso_restrict_structurePushforwardComparisonPlus_of_open g U
  exact isIso_structurePushforwardComparisonPlus_of_openSupport g U 1 a
    (G.map b) c e' ha hb' (fun j hj ↦
      isZero_orderedNestedFirstToLarge_lengthThree_structureHigherDirectImage K j (by omega))

end QtSelection.Geometry.MonomialChart.Atlas
