import QtSelection.Geometry.Character.OrderedChartOverlapArbitraryCoefficients
import QtSelection.Geometry.MonomialChart.Representable.OverlapDeterminantFrame

/-!
# The intrinsic ordered determinant functional on a common Ferrers family
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Character

open Canonical MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u

set_option quotPrecheck false

set_option hygiene false
local notation "CD" => CoordinateRing K (ferrersWords D)
local notation "CE" => CoordinateRing K (ferrersWords E)
local notation "f" => IsScalarTower.toAlgHom K CD T
local notation "g" => IsScalarTower.toAlgHom K CE T
local notation "ID" => (homEquivChartIdeal (f)).val
local notation "IE" => (homEquivChartIdeal (g)).val
local notation "WD" => ⋀[T]^n (Plane (R := T) ⧸ ID)
local notation "WE" => ⋀[T]^n (Plane (R := T) ⧸ IE)
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] {n : ℕ}
  (D E : FerrersIndex.{u} n) (hn : 0 < n) (T : Type u) [CommRing T] [Algebra K T]
  [Algebra (CoordinateRing K (ferrersWords D)) T] [Algebra (CoordinateRing K (ferrersWords E)) T]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) T]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) T]

omit [Algebra ℚ K] in
/-- Equality of the Hilbert points identifies the respective quotient ideals. -/
theorem orderedChartFiberOverlap_ideal_eq
    (h : Spec.algebraMap CD T ≫ ferrersChartInclusion K hn D =
      Spec.algebraMap CE T ≫ ferrersChartInclusion K hn E) : IE = ID :=
  (ideal_eq_of_pointInGlued_eq ferrersWords (ferrersWords_hasOne hn) (f) (g) h).symm

/-- The alternating functional expressed as a map to the intrinsic
determinant of the classified smaller family. -/
def orderedChartDeterminantAlternateInFrame
    (a : reducedOrderedChartRing K D →ₗ[CD] CD) : orderedChartFiberRing K D T →ₗ[T] WD :=
  let frame := topExteriorCoordinate ((homEquivChartIdeal (f)).basis.reindex Equiv.ulift)
  frame.symm.toLinearMap.comp (Module.Dual.baseChange T a)

/-- The intrinsic line-valued functional on the smaller ordered family
has the same value in both Ferrers charts. -/
theorem orderedChartDeterminantAlternateInFrame_overlap
    (h : Spec.algebraMap CD T ≫ ferrersChartInclusion K hn D =
      Spec.algebraMap CE T ≫ ferrersChartInclusion K hn E)
    (a : reducedOrderedChartRing K D →ₗ[CD] CD)
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D)
    (b : reducedOrderedChartRing K E →ₗ[CE] CE)
    (hb : b.comp (orderedChartTautologicalQuotientAlgHom K E hn).toLinearMap = orderedChartAlternate K E)
    (x : orderedChartFiberRing K E T) :
    orderedChartDeterminantAlternateInFrame K D T a (orderedChartFiberOverlapEquiv K D E hn T h x) =
      chartIdealDeterminantTransition (ferrersWords D) (ferrersWords E) (f) Equiv.ulift (g)
        (orderedChartDeterminantAlternateInFrame K E T b x) := by
  let bD := (homEquivChartIdeal (f)).basis.reindex Equiv.ulift
  let bE := (homEquivChartIdeal (g)).basis.reindex Equiv.ulift
  let z : WE := orderedChartDeterminantAlternateInFrame K E T b x
  apply (topExteriorCoordinate bD).injective
  have hz : topExteriorCoordinate bE z = Module.Dual.baseChange T b x :=
    (topExteriorCoordinate bE).apply_symm_apply _
  have hx : Module.Dual.baseChange T a (orderedChartFiberOverlapEquiv K D E hn T h x) =
      (f) (overlapDeterminant K (ferrersWords D) (ferrersWords E)) * Module.Dual.baseChange T b x :=
    DFunLike.congr_fun (orderedChartFiberAlternate_overlap_of_factorial_isUnit K D E hn T h a ha b hb) x
  have hLeft : topExteriorCoordinate bD
      (orderedChartDeterminantAlternateInFrame K D T a (orderedChartFiberOverlapEquiv K D E hn T h x)) =
      Module.Dual.baseChange T a (orderedChartFiberOverlapEquiv K D E hn T h x) :=
    (topExteriorCoordinate bD).apply_symm_apply _
  have hRight := chartIdeal_topExteriorCoordinate_overlap (ferrersWords D) (ferrersWords E)
    (f) Equiv.ulift (g) z
  exact hLeft.trans (hx.trans ((congrArg (_ * ·) hz).symm.trans hRight.symm))

end QtSelection.Geometry.Character
