import QtSelection.Geometry.Character.GraphClosureGlobalSignChartQuotient

/-!
# Scalar compatibility of the ordered graph chart section comparisons
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u

attribute [local instance] graphAmbientCoefficientEquiv_invPair graphAmbientCoefficientEquiv_symm_invPair

set_option quotPrecheck false
set_option hygiene false
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "U" => A ⊗[R] B
local notation "J" => orderedChartMatchingIdeal K D E L R
local notation "c" => hilbertChartTriple K D E L R hn hm h
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] {n m : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
  (R : Type u) [CommRing R] [Algebra K R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords E)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
  (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

attribute [local instance] QtSelection.Geometry.MonomialChart.Atlas.orderedChartInputCommRing
  QtSelection.Geometry.MonomialChart.Atlas.orderedChartInputAlgebra

variable [IsOpenImmersion (hilbertChartTriple K D E L R hn hm h)]

/-- The actual ordered input sections identify with the chart tensor algebra
semilinearly over the ambient chart ring isomorphism. -/
def graphOrderedInputChartSectionsSemilinearEquiv :
    Γ(graphOrderedInputModule K hn hm h, (c).opensRange)
      ≃ₛₗ[(graphAmbientCoefficientEquiv c).toRingHom] U :=
  graphChartSectionsSemilinearEquiv c (graphOrderedInputChart_isPullback K D E L R hn hm h)

/-- The actual ordered matching sections identify with the matching quotient
semilinearly over the ambient chart ring isomorphism. -/
def graphOrderedMatchingChartSectionsSemilinearEquiv :
    Γ(graphOrderedMatchingModule K hn hm h, (c).opensRange)
      ≃ₛₗ[(graphAmbientCoefficientEquiv c).toRingHom] (U ⧸ J) :=
  graphChartSectionsSemilinearEquiv c (graphOrderedMatchingChart_isPullback K D E L R hn hm h)

@[simp]
theorem graphOrderedInputChartSectionsSemilinearEquiv_apply
    (x : Γ(graphOrderedInputModule K hn hm h, (c).opensRange)) :
    graphOrderedInputChartSectionsSemilinearEquiv K D E L R hn hm h x =
      graphOrderedInputChartSectionsEquiv K D E L R hn hm h x := rfl

@[simp]
theorem graphOrderedMatchingChartSectionsSemilinearEquiv_apply
    (x : Γ(graphOrderedMatchingModule K hn hm h, (c).opensRange)) :
    graphOrderedMatchingChartSectionsSemilinearEquiv K D E L R hn hm h x =
      graphOrderedMatchingChartSectionsEquiv K D E L R hn hm h x := rfl

end QtSelection.Geometry.Character
