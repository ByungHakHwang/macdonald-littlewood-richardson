import QtSelection.Geometry.Character.OrderedChartFiberOverlapDual

/-!
# Ordered alternation on a common Ferrers family

The factorial normalization keeps the alternant faithful after arbitrary
coefficient extension. In particular the change of Ferrers basis applies to
families over nested Hilbert charts, where the smaller projection can be nonflat.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u


variable (K : Type u) [Field K] [Algebra ℚ K] {n : ℕ}
  (D E : FerrersIndex.{u} n) (hn : 0 < n) (T : Type u) [CommRing T]

local notation "CD" => CoordinateRing K (ferrersWords D)
local notation "CE" => CoordinateRing K (ferrersWords E)
local notation "R" => reducedOrderedChartRing K D

variable [Algebra (CoordinateRing K (ferrersWords D)) T]
  [Algebra (CoordinateRing K (ferrersWords E)) T]

/-- The descended alternating functional changes by the Ferrers determinant
over every common coefficient ring carrying the two descriptions. -/
theorem orderedChartFiberAlternate_overlap_of_factorial_isUnit
    (h : Spec.algebraMap CD T ≫ ferrersChartInclusion K hn D =
      Spec.algebraMap CE T ≫ ferrersChartInclusion K hn E)
    (a : R →ₗ[CD] CD)
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D)
    (b : reducedOrderedChartRing K E →ₗ[CE] CE)
    (hb : b.comp (orderedChartTautologicalQuotientAlgHom K E hn).toLinearMap = orderedChartAlternate K E) :
    (Module.Dual.baseChange T a).comp (orderedChartFiberOverlapEquiv K D E hn T h).toLinearMap =
      algebraMap CD T (overlapDeterminant K (ferrersWords D) (ferrersWords E)) •
        Module.Dual.baseChange T b := by
  apply orderedChartFiberAlternate_overlap_of_vandermonde K D E hn T h a ha b hb
  let p := Module.Dual.baseChange T a
  let v := affineOrderedChartFiberVandermonde K D hn T
  have hp : p v = (n.factorial : T) := orderedChartBaseChangeAlternate_vandermonde K D hn T a ha
  have hu : IsUnit (n.factorial : ℚ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have huT : IsUnit (n.factorial : T) := by
    simpa only [map_natCast] using hu.map
      ((algebraMap CD T).comp ((algebraMap K CD).comp (algebraMap ℚ K)))
  intro x y hxy
  have he := congrArg p hxy
  change p (x • v) = p (y • v) at he
  rw [map_smul, map_smul, hp, smul_eq_mul, smul_eq_mul] at he
  exact huT.mul_right_cancel he

end QtSelection.Geometry.Character
