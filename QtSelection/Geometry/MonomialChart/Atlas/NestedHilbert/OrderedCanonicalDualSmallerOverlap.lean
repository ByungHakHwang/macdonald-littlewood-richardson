import QtSelection.Geometry.Character.OrderedChartOverlapArbitraryCoefficients
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalNativeOverlap
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedChartTensorIso

/-!
# The smaller ordered family on a nested Ferrers overlap
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open Character Representable

universe u

set_option maxHeartbeats 1700000

variable (K : Type u) [Field K] [Algebra ℚ K] (k : ℕ)
  (D D' : FerrersIndex.{u} (k + 1)) (E E' : FerrersIndex.{u} ((k + 1) + 1))

local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "B" => CoordinateRing K (ferrersWords D)
local notation "B'" => CoordinateRing K (ferrersWords D')
local notation "T" => nestedChartOverlapRing K D E D' E'
local notation "f" => nestedChartOverlapFirstCoeffHom K D E D' E'
local notation "g" => nestedChartOverlapSecondCoeffHom K D E D' E' hn hm

attribute [local instance] nestedChartOverlapAlgebra

/-- The coefficient map from the first description of the smaller family. -/
def orderedNestedOverlapFirstSmallerCoeff : B →ₐ[K] T :=
  (f).comp (nestedChartSmallerCoeffHom K D E)

/-- The coefficient map from the second description of the smaller family. -/
def orderedNestedOverlapSecondSmallerCoeff : B' →ₐ[K] T :=
  (g).comp (nestedChartSmallerCoeffHom K D' E')

abbrev orderedNestedOverlapFirstSmallerAlgebra : Algebra B T :=
  (orderedNestedOverlapFirstSmallerCoeff K k D D' E E').toRingHom.toAlgebra

abbrev orderedNestedOverlapSecondSmallerAlgebra : Algebra B' T :=
  (orderedNestedOverlapSecondSmallerCoeff K k D D' E E').toRingHom.toAlgebra

local notation "j" => nestedChartToGlobal K D E hn hm
local notation "j'" => nestedChartToGlobal K D' E' hn hm
local notation "p" => nestedHilbertFirstProjection K (k + 1) ((k + 1) + 1)
local notation "α" => orderedNestedOverlapFirstSmallerCoeff K k D D' E E'
local notation "β" => orderedNestedOverlapSecondSmallerCoeff K k D D' E E'

omit [Algebra ℚ K] in
/-- The two smaller Ferrers points are projections of the same nested family. -/
theorem orderedNestedOverlapSmaller_classifying_eq :
    Spec.map (CommRingCat.ofHom (α).toRingHom) ≫ ferrersChartInclusion K hn D =
      Spec.map (CommRingCat.ofHom (β).toRingHom) ≫ ferrersChartInclusion K hn D' := by
  let a := Spec.map (CommRingCat.ofHom (f).toRingHom)
  let b := Spec.map (CommRingCat.ofHom (g).toRingHom)
  let i := ferrersChartInclusion K hn D
  let i' := ferrersChartInclusion K hn D'
  have ha : Spec.map (CommRingCat.ofHom (α).toRingHom) =
      a ≫ Spec.algebraMap B (nestedChartRing K D E) :=
    (spec_algHom_comp (f) (nestedChartSmallerCoeffHom K D E)).symm
  have hb : Spec.map (CommRingCat.ofHom (β).toRingHom) =
      b ≫ Spec.algebraMap B' (nestedChartRing K D' E') :=
    (spec_algHom_comp (g) (nestedChartSmallerCoeffHom K D' E')).symm
  have hj := nestedChartToGlobal_comp_firstProjection K k D E
  have hj' := nestedChartToGlobal_comp_firstProjection K k D' E'
  have hq : a ≫ j = b ≫ j' := nestedChartOverlapClassifying_eq K (n := k + 1) hn D D' E E'
  calc
    _ = a ≫ Spec.algebraMap B (nestedChartRing K D E) ≫ i :=
      (congrArg (· ≫ i) ha).trans (Category.assoc _ _ _)
    _ = a ≫ j ≫ p := congrArg (a ≫ ·) hj.symm
    _ = b ≫ j' ≫ p := ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ p) hq)).trans (Category.assoc _ _ _)
    _ = b ≫ Spec.algebraMap B' (nestedChartRing K D' E') ≫ i' := congrArg (b ≫ ·) hj'
    _ = _ := ((congrArg (· ≫ i') hb).trans (Category.assoc _ _ _)).symm

attribute [local instance] orderedNestedOverlapFirstSmallerAlgebra orderedNestedOverlapSecondSmallerAlgebra

end QtSelection.Geometry.MonomialChart.Atlas
