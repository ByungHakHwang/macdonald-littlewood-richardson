import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedPresentations
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.Smooth
import QtSelection.Geometry.Punctual.SmoothStalkDepth

/-!
# Local depth of the ordered nested Hilbert scheme under flatness
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u


variable (K : Type u) [Field K] [Algebra ℚ K] (k : ℕ)

local notation "Y" => orderedNestedFirstScheme K k
local notation "N" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "a" => orderedNestedFirstToNested K k
local notation "b" => nestedHilbertToBase K (k + 1) ((k + 1) + 1)

/-- The ordered nested scheme is finite over the ordinary nested incidence. -/
instance orderedNestedFirstToNested_isFinite : IsFinite a := by
  change IsFinite (schemeReductionι _ ≫ pullback.fst _ _)
  infer_instance

/-- Over a field the ordered nested incidence is locally Noetherian. -/
instance orderedNestedFirstScheme_isLocallyNoetherian : IsLocallyNoetherian Y := by
  have : LocallyOfFiniteType b := inferInstance
  have : LocallyOfFiniteType a := inferInstance
  exact LocallyOfFiniteType.isLocallyNoetherian (a ≫ b)

/-- Flatness over the smooth ordinary nested scheme gives Cohen–Macaulay
local rings on the actual ordered nested incidence. -/
theorem orderedNestedFirst_stalk_depth_eq_krullDim_of_flat [Flat a] (x : Y) :
    (IsLocalRing.depth (ModuleCat.of ((Y).presheaf.stalk x) ((Y).presheaf.stalk x)) : WithBot ℕ∞) =
      ringKrullDim ((Y).presheaf.stalk x) := by
  let : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian b
  exact stalk_depth_eq_ringKrullDim_of_flat_locallyQuasiFinite a x
    (stalk_depth_eq_ringKrullDim_of_smooth b (a x))

end QtSelection.Geometry.MonomialChart.Atlas
