import QtSelection.Geometry.Cohomology.FlatStructureComparison
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedOffDiagonalProduct
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualDerivedComparison

/-!
# The larger-length step of the ordered nested derived comparison
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QtSelection.Geometry.Cohomology

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u


variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)

local notation "X" => isospectralHilbertScheme K (Nat.succ_pos (k + 1))
local notation "Y" => orderedNestedFirstScheme K k
local notation "f" => orderedNestedFirstToLarge K k
local notation "U" => orderedIsospectralVerticalOffDiagonalOpen K k
local notation "V" => (f) ⁻¹ᵁ (U)

/-- Local decompositions off the common vertical coordinate reduce the
structure comparison there to the smaller ordered nested projections. -/
theorem structureComparisonIsIso_orderedNestedFirstToLarge_offDiagonal
    (hSmall : ∀ j < k, StructureComparisonIsIso (orderedNestedFirstToLarge K j)) :
    StructureComparisonIsIso ((f) ∣_ (U)) := by
  apply structureComparisonIsIso_of_neighborhoods
  intro x
  let z : (X) := x.val
  obtain ⟨W, hz, hWU, hW⟩ := exists_orderedNestedOffDiagonal_restrict K z x.property
  let W' := (U).ι ⁻¹ᵁ W
  have hImage : (U).ι ''ᵁ W' = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hWU]
  have hCmp : StructureComparisonIsIso ((f) ∣_ W) := by
    rcases hW with hIso | ⟨j, hj, s, t, ht, hP⟩
    · exact structureComparisonIsIso_of_isIso _
    · let : IsLocallyNoetherian (isospectralHilbertScheme K (Nat.succ_pos (j + 1))) :=
        LocallyOfFiniteType.isLocallyNoetherian (isospectralToBase K (Nat.succ_pos (j + 1)))
      exact structureComparisonIsIso_of_flat_baseChange hP.flip (hSmall j hj)
  refine ⟨W', hz, structureComparisonIsIso_of_arrowIso ?_ hCmp⟩
  exact morphismRestrictRestrict (f) (U) W' ≪≫ morphismRestrictEq (f) hImage

/-- In length at least four, the actual ordered nested projection has
isomorphic derived structure comparison if the shorter isospectral
projection is flat and shorter ordered nested comparisons are isomorphisms. -/
theorem structureComparisonIsIso_orderedNestedFirstToLarge_of_induction
    [Flat (isospectralToHilbert K (Nat.succ_pos k))] (hk : 3 < k + 2)
    (hSmall : ∀ j < k, StructureComparisonIsIso (orderedNestedFirstToLarge K j)) :
    StructureComparisonIsIso (f) := by
  let : HasDerivedCategory.{u + 1} (X).Modules := HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} (Y).Modules := HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} (U).toScheme.Modules := HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} (V).toScheme.Modules := HasDerivedCategory.standard _
  have : IsIso (structurePushforwardComparisonPlus ((f) ∣_ (U))) :=
    structureComparisonIsIso_orderedNestedFirstToLarge_offDiagonal K k hSmall
  exact isIso_orderedNestedFirstToLarge_structureComparison_of_smaller_flat K k hk
    (isIso_restrict_structurePushforwardComparisonPlus_of_open (f) (U))

end QtSelection.Geometry.MonomialChart.Atlas
