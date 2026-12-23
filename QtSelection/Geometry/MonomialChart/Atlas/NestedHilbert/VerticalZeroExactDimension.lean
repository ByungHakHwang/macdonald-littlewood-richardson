import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.VerticalZeroDimension
import QtSelection.Geometry.Punctual.NestedSupportFieldDescent

/-!
# Haiman's dimension of the vertical-zero ordered nested locus
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (K : Type u) [Field K] [Algebra ℚ K]

/-- The actual ordered nested Hilbert scheme of lengths `k + 1, k + 2`
has vertical-zero locus of dimension exactly `k + 2`. -/
theorem orderedNestedVerticalZero_topologicalKrullDim_eq (k : ℕ) :
    topologicalKrullDim (orderedNestedVerticalZero K k) = ((k + 2 : ℕ) : WithBot ℕ∞) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let : Infinite K := Infinite.of_injective (fun j : ℕ ↦ (j : K)) Nat.cast_injective
  apply le_antisymm _ (orderedNestedVerticalZero_topologicalKrullDim_ge K k)
  apply orderedNestedVerticalZero_topologicalKrullDim_le_of_punctual K k
  intro L _ _ _ _ d F G h c hForm
  exact exists_nestedPunctualCentre_parameterRing (K := K) F G h c hForm

end QtSelection.Geometry.MonomialChart.Atlas
