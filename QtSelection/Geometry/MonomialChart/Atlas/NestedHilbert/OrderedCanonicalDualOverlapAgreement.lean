import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualNativePureOverlapCriterion
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualOverlapFirstEvaluation
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualOverlapSecondEvaluation
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualOverlapTargetTransition
import QtSelection.Geometry.Punctual.ProjectiveMatchingFrame

/-!
# Compatibility of the ordered determinant comparison on every Ferrers overlap
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open Character Representable

universe u

set_option maxRecDepth 3600
set_option maxHeartbeats 2200000

set_option quotPrecheck false
set_option hygiene false
local notation "hn" => Nat.succ_pos k
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]
  (k : ℕ) [Flat (isospectralToHilbert K (Nat.succ_pos k))]
  (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m)

private abbrev orderedCanonicalDualAgreementIndex (_K : Type u) (k : ℕ) :=
  CompatibleNestedFerrersPair.{u} (k + 1)

local notation "I" => orderedCanonicalDualAgreementIndex K k

attribute [local instance] nestedChartOverlapAlgebra orderedNestedOverlapFirstSmallerAlgebra
  orderedNestedOverlapSecondSmallerAlgebra

omit [IsAlgClosed K] in
private theorem orderedCanonicalDualUseOriginalProjectivity (D : FerrersIndex.{u} (k + 1)) :
    Module.Projective (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D) := by
  let C := CoordinateRing K (ferrersWords D)
  let A := reducedOrderedChartRing K D
  let : Module.Finite C A := reducedOrderedChartRing_finite K D hn
  let : Module.Flat C A := reducedOrderedChartRing_flat_of_isospectralToHilbert_flat K D hn
  let : Algebra.FiniteType K C := Algebra.FiniteType.quotient K (equationIdeal K (ferrersWords D))
  let : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing K C
  let : Module.FinitePresentation C A := Module.finitePresentation_of_finite C A
  exact Module.Flat.projective_of_finitePresentation

omit [IsAlgClosed K] in
private theorem orderedCanonicalDualUseBaseChangeProjectivity
    (D : FerrersIndex.{u} (k + 1)) (R : Type u) [CommRing R]
    [Algebra (CoordinateRing K (ferrersWords D)) R] :
    Module.Projective R (orderedChartFiberRing K D R) := by
  let : Module.Projective (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D) :=
    orderedCanonicalDualUseOriginalProjectivity K k D
  exact Module.Projective.tensorProduct

/-- The normalized ordered determinant comparisons agree on the actual
intersections of the compatible Ferrers cover. -/
theorem orderedCanonicalDualNormalizedInverseIntersectionAgreement_unconditional :
    OrderedCanonicalDualNormalizedInverseIntersectionAgreement K k hSocle := by
  let BF (i : I) := CoordinateRing K (ferrersWords i.val.1)
  let CF (i : I) := reducedOrderedChartRing K i.val.1
  let T (i j : I) := nestedChartOverlapRing K i.val.1 i.val.2 j.val.1 j.val.2
  let (i : I) : Module.Finite (BF i) (CF i) := reducedOrderedChartRing_finite K i.val.1 hn
  let (i : I) : Module.Projective (BF i) (CF i) := orderedCanonicalDualUseOriginalProjectivity K k i.val.1
  let (i j : I) : Module.Finite (T i j) (orderedChartFiberRing K i.val.1 (T i j)) :=
    orderedChartFiberRing_finite K i.val.1 (T i j) hn
  let (i j : I) : Module.Projective (T i j) (orderedChartFiberRing K i.val.1 (T i j)) :=
    orderedCanonicalDualUseBaseChangeProjectivity K k i.val.1 (T i j)
  let (i j : I) : Module.Finite (T i j) (orderedChartFiberRing K j.val.1 (T i j)) :=
    orderedChartFiberRing_finite K j.val.1 (T i j) hn
  let (i j : I) : Module.Projective (T i j) (orderedChartFiberRing K j.val.1 (T i j)) :=
    orderedCanonicalDualUseBaseChangeProjectivity K k j.val.1 (T i j)
  let I₀ (i : I) := exists_ferrersWords_optionEquiv i.val.1 i.val.2 i.property
  refine OrderedCanonicalDualNormalizedInverseIntersectionAgreement.of_native_pure_generators K k hSocle
    (fun i j ↦ orderedCanonicalDualOverlapActualPairing K k i.val.1 i.val.2 j.val.1 j.val.2 hSocle
      i.property (I₀ i).choose (I₀ i).choose_spec.1) ?_ ?_
  · intro i j a l x
    exact (orderedCanonicalDualOverlapActualPairing_first K k i.val.1 i.val.2 j.val.1 j.val.2 hSocle
      i.property (I₀ i).choose (I₀ i).choose_spec.1
      (orderedCanonicalDualOverlapActualPairing K k i.val.1 i.val.2 j.val.1 j.val.2 hSocle
        i.property (I₀ i).choose (I₀ i).choose_spec.1)
      (orderedCanonicalDualOverlapActualPairing_native K k i.val.1 i.val.2 j.val.1 j.val.2 hSocle
        i.property (I₀ i).choose (I₀ i).choose_spec.1) a x l :)
  · intro i j a l x
    exact (orderedCanonicalDualOverlapActualPairing_second K k i.val.1 i.val.2 j.val.1 j.val.2 hSocle
      i.property (I₀ i).choose (I₀ i).choose_spec.1
      j.property (I₀ j).choose (I₀ j).choose_spec.1
      (orderedCanonicalDualOverlapActualPairing K k i.val.1 i.val.2 j.val.1 j.val.2 hSocle
        i.property (I₀ i).choose (I₀ i).choose_spec.1)
      (orderedCanonicalDualOverlapActualPairing_native K k i.val.1 i.val.2 j.val.1 j.val.2 hSocle
        i.property (I₀ i).choose (I₀ i).choose_spec.1)
      (orderedCanonicalDualOverlapTargetSectionIso_hom_second_tmul K k i.val.1 i.val.2 j.val.1 j.val.2)
      a x l :)

end QtSelection.Geometry.MonomialChart.Atlas
