import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FiniteFreeCover
import QtSelection.Geometry.Column.SplittingCurvilinearRowPairing
import QtSelection.Geometry.Column.LengthThreeHookPerfect

/-!
# Finite freeness and perfect alternation at length three

The Ferrers cover has the curvilinear row and column, together with the
hook chart with monomial basis (1, x, y). All three reduced ordered algebras
are free of rank six and have perfect determinant pairings.
-/

noncomputable section

open AlgebraicGeometry

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QtSelection.Geometry.Column

private abbrev hookIndexAt (_ : Type u) : FerrersIndex.{u} 3 := lengthThreeHookIndex

private abbrev HookChart (K : Type u) [CommRing K] :=
  CoordinateRing K (ferrersWords (hookIndexAt K))
private abbrev HookOrdered (K : Type u) [CommRing K] :=
  reducedOrderedChartRing K (hookIndexAt K)

variable (K : Type u) [Field K] [CharZero K] [Algebra ℚ K]
variable (D : FerrersIndex.{u} 3)

local notation "positiveThree" => (show 0 < 3 by decide)
local notation "ChartRing" => CoordinateRing K (ferrersWords D)
local notation "OrderedRing" => reducedOrderedChartRing K D

/-- Each reduced ordered algebra above a length-three chart is free. -/
theorem lengthThreeReducedOrderedChart_free : Module.Free ChartRing OrderedRing := by
  rcases ferrersIndex_three_classification D with rfl | rfl | rfl
  · exact curvilinearReducedChart_free K positiveThree
  · exact curvilinearRowReducedChart_free K positiveThree
  · exact Module.Free.of_basis (lengthThreeHookReducedChart_hasBasis K).some

/-- Every stalk of a length-three reduced ordered chart algebra has rank six. -/
theorem lengthThreeReducedOrderedChart_rankAtStalk (p : PrimeSpectrum ChartRing) :
    Module.rankAtStalk (R := ChartRing) OrderedRing p = 6 := by
  rcases ferrersIndex_three_classification D with rfl | rfl | rfl
  · exact curvilinearReducedChart_rankAtStalk K positiveThree p
  · exact curvilinearRowReducedChart_rankAtStalk K positiveThree p
  · obtain ⟨B⟩ := lengthThreeHookReducedChart_hasBasis K
    let : Module.Free (HookChart K) (HookOrdered K) := Module.Free.of_basis B
    let : Module.Finite (HookChart K) (HookOrdered K) := Module.Finite.of_basis B
    let : Nontrivial (HookChart K) := p.nontrivial
    rw [Module.rankAtStalk_eq_finrank_of_free, Module.finrank_eq_card_basis B, Fintype.card_fin]
    rfl

/-- The unique descended determinant functional on every length-three chart
induces a perfect multiplication pairing. -/
theorem lengthThreeReducedOrderedChart_existsUnique_perfect_alternate :
    ∃! a : OrderedRing →ₗ[ChartRing] ChartRing,
      a.comp (orderedChartTautologicalQuotientAlgHom K D positiveThree).toLinearMap =
        orderedChartAlternate K D ∧ Function.Bijective (splittingProductPairing a) := by
  rcases ferrersIndex_three_classification D with rfl | rfl | rfl
  · exact curvilinearReducedChart_existsUnique_perfect_alternate K positiveThree
  · exact curvilinearRowReducedChart_existsUnique_perfect_alternate K positiveThree
  · exact lengthThreeHookReducedChart_existsUnique_perfect_alternate K

/-- Every base change of a length-three chart preserves the perfect descended pairing. -/
theorem lengthThreeReducedOrderedChart_alternate_pairing_baseChange (T : Type*)
    [CommRing T] [Algebra ChartRing T] (a : OrderedRing →ₗ[ChartRing] ChartRing)
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom K D positiveThree).toLinearMap =
      orderedChartAlternate K D) :
    Function.Bijective (splittingProductPairing (Module.Dual.baseChange T a)) := by
  obtain ⟨b, hb, _⟩ := lengthThreeReducedOrderedChart_existsUnique_perfect_alternate K D
  have hab : a = b := by
    apply LinearMap.ext
    intro x
    obtain ⟨q, rfl⟩ := orderedChartTautologicalQuotient_surjective K D positiveThree x
    exact (DFunLike.congr_fun ha q).trans (DFunLike.congr_fun hb.1 q).symm
  rw [hab]
  let : Module.Free ChartRing OrderedRing := lengthThreeReducedOrderedChart_free K D
  let : Module.Finite ChartRing OrderedRing := reducedOrderedChartRing_finite K D positiveThree
  exact splittingProductPairing_bijective_baseChange T b hb.2

/-- The actual length-three isospectral projection is flat over the whole Hilbert scheme. -/
theorem lengthThreeIsospectralToHilbert_flat : Flat (isospectralToHilbert K positiveThree) :=
  isospectralToHilbert_flat_of_orderedChart_free K positiveThree (lengthThreeReducedOrderedChart_free K)

/-- The rank of the actual length-three isospectral projection is six everywhere. -/
theorem lengthThreeIsospectralToHilbert_finrank (y : ferrersScheme K positiveThree) :
    (isospectralToHilbert K positiveThree).finrank y = 6 :=
  isospectralToHilbert_finrank_of_orderedChart_free_rank K positiveThree
    (lengthThreeReducedOrderedChart_free K) 6 (lengthThreeReducedOrderedChart_rankAtStalk K) y

end QtSelection.Geometry.MonomialChart.Atlas
