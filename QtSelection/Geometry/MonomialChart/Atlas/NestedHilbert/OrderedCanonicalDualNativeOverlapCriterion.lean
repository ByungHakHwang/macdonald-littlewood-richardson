import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualOverlapCommonEvaluation
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedOverlapAlgebraSpan
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedOverlapDeterminantGenerators

/-!
# The overlap criterion on native Ferrers generators
-/

noncomputable section

open AlgebraicGeometry

namespace QtSelection.Geometry.MonomialChart.Atlas

open Character

universe u


private abbrev nativeOverlapCriterionIndex (_K : Type u) (k : ℕ) := CompatibleNestedFerrersPair.{u} (k + 1)


variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]
  (k : ℕ) [Flat (isospectralToHilbert K (Nat.succ_pos k))]
  (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m)


end QtSelection.Geometry.MonomialChart.Atlas
