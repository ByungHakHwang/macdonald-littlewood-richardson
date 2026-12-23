import QtSelection.Geometry.Character.OrderedChartFiberOverlapDual

/-!
# The dual transition on the standard Ferrers overlap

On the actual localization defining a Ferrers overlap, the Hilbert
classifying morphisms coincide by the atlas gluing condition.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u

variable (S : Type u) [CommRing S] {n : ℕ} (D E : FerrersIndex.{u} n) (hn : 0 < n)

local notation "CD" => CoordinateRing S (ferrersWords D)
local notation "CE" => CoordinateRing S (ferrersWords E)
local notation "T" => OverlapRing S (ferrersWords D) (ferrersWords E)

/-- The second Ferrers algebra acts on the localization through its
transition homomorphism. -/
abbrev ferrersOverlapSecondAlgebra : Algebra CE T :=
  (otherChartOnOverlap S (ferrersWords D) (ferrersWords E)).toRingHom.toAlgebra

attribute [local instance] ferrersOverlapSecondAlgebra

/-- The two maps represented by the standard localization coincide in
the Hilbert scheme. -/
theorem ferrersOverlap_classifying_eq :
    Spec.algebraMap CD T ≫ ferrersChartInclusion S hn D =
      Spec.algebraMap CE T ≫ ferrersChartInclusion S hn E := by
  let w := ferrersWords D
  let v := ferrersWords E
  change inclusion S w v ≫ ferrersChartInclusion S hn D =
    Spec.map (CommRingCat.ofHom (otherChartOnOverlap S w v).toRingHom) ≫ ferrersChartInclusion S hn E
  calc
    _ = transition S w v ≫ inclusion S v w ≫ ferrersChartInclusion S hn E :=
      ((glueData S ferrersWords (ferrersWords_hasOne hn)).glue_condition D E).symm
    _ = _ := (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ ferrersChartInclusion S hn E) (transition_comp_inclusion S w v))

variable [Algebra ℚ S]

/-- The two descended functionals on the ordered Ferrers localization
have the dual determinant transition of the underlying atlas. -/
theorem orderedChartFiberAlternate_nativeOverlap
    (a : reducedOrderedChartRing S D →ₗ[CD] CD)
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom S D hn).toLinearMap = orderedChartAlternate S D)
    (b : reducedOrderedChartRing S E →ₗ[CE] CE)
    (hb : b.comp (orderedChartTautologicalQuotientAlgHom S E hn).toLinearMap = orderedChartAlternate S E)
    (hV : Function.Injective (fun r : CD ↦ r • reducedOrderedChartVandermonde S D hn)) :
    (Module.Dual.baseChange T a).comp
        (orderedChartFiberOverlapEquiv S D E hn T (ferrersOverlap_classifying_eq S D E hn)).toLinearMap =
      algebraMap CD T (overlapDeterminant S (ferrersWords D) (ferrersWords E)) •
        Module.Dual.baseChange T b := by
  let : Module.Flat CD T := IsLocalization.flat T (.powers (overlapDeterminant S
    (ferrersWords D) (ferrersWords E)))
  exact orderedChartFiberAlternate_overlap S D E hn T (ferrersOverlap_classifying_eq S D E hn) a ha b hb hV

end QtSelection.Geometry.Character
