import QtSelection.Geometry.Column.LengthThreeHookMoments
import QtSelection.Geometry.Column.LengthThreeHookPairing
import QtSelection.Geometry.Column.LengthThreeHookFaithful

/-!
# Finite freeness and perfect alternation on the length-three hook

The determinant descends on the actual reduced chart. Computing its moments
in the six explicit generators identifies a basis and a perfect pairing.
-/

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas MonomialChart.Representable

universe u

private abbrev hookIndexAt (_ : Type u) : FerrersIndex.{u} 3 := lengthThreeHookIndex

variable (K : Type u) [Field K] [CharZero K] [Algebra ℚ K]

local notation "D" => hookIndexAt K
local notation "positiveThree" => (show 0 < 3 by decide)
local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing K D
local notation "qMap" => orderedChartTautologicalQuotientAlgHom K D positiveThree
local notation "generators" => lengthThreeHookGenerators (lengthThreeHookCoordinates K)

omit [Algebra ℚ K] in
private theorem hook_alternate_descends :
    ∃ τ : Reduced →ₗ[Chart] Chart,
      τ.comp (qMap).toLinearMap = orderedChartAlternate K D := by
  exact reducedOrderedChart_alternate_descends K D positiveThree
    (lengthThreeHookVandermonde_faithful K)

omit [CharZero K] in
private theorem hook_basis_and_perfect (τ : Reduced →ₗ[Chart] Chart)
    (hτ : τ.comp (qMap).toLinearMap = orderedChartAlternate K D) :
    ∃ b : Module.Basis (Fin 6) Chart Reduced,
      (⇑b = generators) ∧ Function.Bijective (splittingProductPairing τ) := by
  have hQ : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hTwo : IsUnit (2 : Chart) := by
    simpa only [map_ofNat] using hQ.map ((algebraMap K Chart).comp (algebraMap ℚ K))
  exact lengthThreeHook_basis_and_perfect_pairing generators τ (lengthThreeHook_span_eq_top K)
    (lengthThreeHook_pairing_below_antidiagonal K τ hτ)
    (lengthThreeHook_pairing_antidiagonal_isUnit K τ hτ hTwo)

/-- The six explicit generators form a basis of the actual reduced hook algebra. -/
theorem lengthThreeHookReducedChart_hasGeneratorBasis :
    ∃ b : Module.Basis (Fin 6) Chart Reduced, ⇑b = generators := by
  obtain ⟨τ, hτ⟩ := hook_alternate_descends K
  obtain ⟨b, hb, _⟩ := hook_basis_and_perfect K τ hτ
  exact ⟨b, hb⟩

/-- The actual reduced hook algebra is free on six generators. -/
theorem lengthThreeHookReducedChart_hasBasis : Nonempty (Module.Basis (Fin 6) Chart Reduced) := by
  obtain ⟨b, _⟩ := lengthThreeHookReducedChart_hasGeneratorBasis K
  exact ⟨b⟩

/-- The actual reduced hook algebra has a unique descended determinant functional,
and the functional induces a perfect multiplication pairing. -/
theorem lengthThreeHookReducedChart_existsUnique_perfect_alternate :
    ∃! τ : Reduced →ₗ[Chart] Chart,
      τ.comp (qMap).toLinearMap = orderedChartAlternate K D ∧
        Function.Bijective (splittingProductPairing τ) := by
  obtain ⟨τ, hτ⟩ := hook_alternate_descends K
  obtain ⟨_, _, h⟩ := hook_basis_and_perfect K τ hτ
  refine ⟨τ, ⟨hτ, h⟩, fun v hv ↦ ?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨q, rfl⟩ := orderedChartTautologicalQuotient_surjective K D positiveThree x
  exact (DFunLike.congr_fun hv.1 q).trans (DFunLike.congr_fun hτ q).symm

end QtSelection.Geometry.Column
