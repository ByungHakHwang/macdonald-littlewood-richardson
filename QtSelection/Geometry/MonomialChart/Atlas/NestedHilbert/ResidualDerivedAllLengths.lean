import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.LengthThreeDerivedComparison
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualDerivedInduction

/-!
# The ordered nested structure comparison in arbitrary length
-/

noncomputable section

open AlgebraicGeometry QtSelection.Geometry.Cohomology

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]

/-- Flatness of the predecessor isospectral projections suffices for the
canonical derived structure comparison of the ordered nested projection. -/
theorem structureComparisonIsIso_orderedNestedFirstToLarge_of_smaller_flat_range
    (k : ℕ) (hFlat : ∀ j ≤ k, Flat (isospectralToHilbert K (Nat.succ_pos j))) :
    StructureComparisonIsIso (orderedNestedFirstToLarge K k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h0 : k = 0
    · subst k
      exact orderedNestedLengthTwo_structureComparisonIsIso K
    by_cases h1 : k = 1
    · subst k
      exact orderedNestedLengthThree_structureComparisonIsIso K
    let hCurrent : Flat (isospectralToHilbert K (Nat.succ_pos k)) := hFlat k le_rfl
    exact structureComparisonIsIso_orderedNestedFirstToLarge_of_induction K k
      (by omega) (fun j hj ↦ ih j hj (fun i hi ↦ hFlat i (hi.trans hj.le)))

end QtSelection.Geometry.MonomialChart.Atlas
