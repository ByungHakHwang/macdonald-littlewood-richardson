import QtSelection.Geometry.Canonical.DeterminantProductDual
import QtSelection.Geometry.Canonical.TopExteriorCoordinate
import QtSelection.Geometry.Character.HaimanPairingOfFlat

/-!
# The determinant twist of the ordered chart dual

The descended alternation has values in the top exterior power of the
tautological algebra. Perfectness identifies the relative dual with the
pullback of the dual determinant line on a Ferrers chart.
-/

noncomputable section

open AlgebraicGeometry
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Canonical Column MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]
variable {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n)

local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "Taut" => Plane (R := Chart) ⧸ orderedChartTautologicalIdeal K D
local notation "Reduced" => reducedOrderedChartRing K D
local notation "Det" => ⋀[Chart]^n Taut
local notation "quot" => orderedChartTautologicalQuotientAlgHom K D hn

private def determinantFrame : Det ≃ₗ[Chart] Chart :=
  topExteriorCoordinate ((orderedChartTautologicalBasis K D).reindex Equiv.ulift)

/-- The alternation functional on the labelled tautological algebra
with values in its intrinsic determinant module. -/
def orderedChartDeterminantAlternate : orderedChartLabelledRing K D →ₗ[Chart] Det :=
  (determinantFrame K D).symm.toLinearMap.comp (orderedChartAlternate K D)

/-- The intrinsic determinant functional descends to the actual reduced
ordered chart. -/
def reducedOrderedChartDeterminantAlternate : Reduced →ₗ[Chart] Det := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  exact (determinantFrame K D).symm.toLinearMap.comp
    (Classical.choose (reducedOrderedChart_alternate_descends_charZero K D hn))

/-- The descended line-valued map agrees with alternation on the
labelled tautological algebra. -/
theorem reducedOrderedChartDeterminantAlternate_comp :
    (reducedOrderedChartDeterminantAlternate K D hn).comp (quot).toLinearMap =
      orderedChartDeterminantAlternate K D := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  unfold reducedOrderedChartDeterminantAlternate orderedChartDeterminantAlternate
  rw [LinearMap.comp_assoc, Classical.choose_spec (reducedOrderedChart_alternate_descends_charZero K D hn)]

omit [IsAlgClosed K] in
/-- A perfect descended alternation identifies the relative dual of the
ordered chart with the extension of the dual tautological determinant. -/
def reducedOrderedChartDeterminantDualEquiv_of_perfectAlternate
    (hPerfect : ∃ a : Reduced →ₗ[Chart] Chart,
      a.comp (quot).toLinearMap = orderedChartAlternate K D ∧
        Function.Bijective (splittingProductPairing a)) :
    Reduced ⊗[Chart] Module.Dual Chart Det ≃ₗ[Reduced] affineAlgebraDual Chart Reduced := by
  let θ := reducedOrderedChartDeterminantAlternate K D hn
  let e := determinantFrame K D
  refine determinantProductDualEquiv θ e ?_
  obtain ⟨τ, hτ, hp⟩ := hPerfect
  have he : e.toLinearMap.comp θ = τ := by
    apply LinearMap.ext
    intro a
    obtain ⟨x, rfl⟩ := orderedChartTautologicalQuotient_surjective K D hn a
    have hx := DFunLike.congr_fun (reducedOrderedChartDeterminantAlternate_comp K D hn) x
    change θ (quot x) = e.symm (orderedChartAlternate K D x) at hx
    change e (θ (quot x)) = τ (quot x)
    rw [hx, e.apply_symm_apply]
    exact (DFunLike.congr_fun hτ x).symm
  simpa only [he] using hp

end QtSelection.Geometry.Character
