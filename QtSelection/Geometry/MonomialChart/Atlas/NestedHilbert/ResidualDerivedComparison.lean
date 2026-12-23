import QtSelection.Geometry.Cohomology.OpenSupportDepth
import QtSelection.Geometry.Cohomology.OpenSupportImageTriangle
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedRawReducedGlobal
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualHigherDirectImage
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.VerticalDiagonalSourceDepth

/-!
# Derived structure comparison for the ordered nested projection

The support extension uses the common vertical-coordinate locus. Its
depth supplies the lower range while the residual-line fibres supply the
upper range.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QtSelection.Geometry.Cohomology

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u z


variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)

local notation "X" => isospectralHilbertScheme K (Nat.succ_pos (k + 1))
local notation "Y" => orderedNestedFirstScheme K k
local notation "f" => orderedNestedFirstToLarge K k
local notation "U" => orderedIsospectralVerticalOffDiagonalOpen K k
local notation "V" => (f) ⁻¹ᵁ (U)

/-- In length at least four, the ordered nested structure comparison
extends from the complement of the common vertical-coordinate locus.
Flatness over the ordinary nested scheme supplies the source depth. -/
theorem isIso_orderedNestedFirstToLarge_structureComparison_of_offDiagonal
    [Flat (orderedNestedFirstToNested K k)]
    [HasDerivedCategory.{z} (X).Modules] [HasDerivedCategory.{z} (Y).Modules]
    [HasDerivedCategory.{z} (U).toScheme.Modules] [HasDerivedCategory.{z} (V).toScheme.Modules]
    (hk : 3 < k + 2)
    (hOpen : IsIso ((Scheme.Modules.restrictFunctor (U).ι).rightDerivedFunctorPlus.map
      (structurePushforwardComparisonPlus (f)))) :
    IsIso (structurePushforwardComparisonPlus (f)) := by
  let : IsLocallyNoetherian (X) :=
    LocallyOfFiniteType.isLocallyNoetherian (isospectralToBase K (Nat.succ_pos (k + 1)))
  obtain ⟨S, a, c, hT, hS⟩ := exists_openSupportTriangle_of_stalk_depth (U) (k + 1) (by omega)
    (orderedIsospectralVerticalDiagonal_stalk_depth_ge K k)
  have hV (y : (Y)) (hy : y ∉ (V)) :
      ((k + 1 : ℕ) : ℕ∞) ≤
      IsLocalRing.depth (ModuleCat.of ((Y).presheaf.stalk y) ((Y).presheaf.stalk y)) := by
    apply orderedNestedVerticalDiagonal_stalk_depth_ge K k y
    simpa only [orderedNestedVerticalOffDiagonalOpen_eq_preimage K k] using hy
  obtain ⟨P, b, e, hP, hPbound⟩ :=
    exists_openSupportTriangle_of_stalk_depth (V) (k + 1) (by omega) hV
  obtain ⟨e', hT'⟩ := exists_derivedOpenSupportPushforwardTriangle (f) (U) b e hP
  let G := (Scheme.Modules.pushforward (f)).rightDerivedFunctorPlus
  have hB := rightDerivedFunctorPlus_isGE (Scheme.Modules.pushforward (f)) P ((k + 1 : ℕ) : ℤ)
  have hIdx : ((k + 1 : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) + 2 := by omega
  let : S.IsGE (((k - 1 : ℕ) : ℤ) + 2) := hIdx ▸ hS
  let : (G.obj P).IsGE (((k - 1 : ℕ) : ℤ) + 2) := hIdx ▸ hB
  exact isIso_structurePushforwardComparisonPlus_of_openSupport (f) (U) (k - 1) a
    (G.map b) c e' hT hT' (fun i hi ↦
      isZero_orderedNestedFirstToLarge_structureHigherDirectImage K k i hk (by omega))

/-- The ordered nested comparison extends across the actual diagonal
from flatness at the shorter length and comparison on the off-diagonal open. -/
theorem isIso_orderedNestedFirstToLarge_structureComparison_of_smaller_flat
    [Flat (isospectralToHilbert K (Nat.succ_pos k))]
    [HasDerivedCategory.{z} (X).Modules] [HasDerivedCategory.{z} (Y).Modules]
    [HasDerivedCategory.{z} (U).toScheme.Modules] [HasDerivedCategory.{z} (V).toScheme.Modules]
    (hk : 3 < k + 2)
    (hOpen : IsIso ((Scheme.Modules.restrictFunctor (U).ι).rightDerivedFunctorPlus.map
      (structurePushforwardComparisonPlus (f)))) :
    IsIso (structurePushforwardComparisonPlus (f)) := by
  let : Flat (orderedNestedFirstToNested K k) := orderedNestedFirstToNested_flat_of_smaller_flat K k
  exact isIso_orderedNestedFirstToLarge_structureComparison_of_offDiagonal K k hk hOpen

end QtSelection.Geometry.MonomialChart.Atlas
