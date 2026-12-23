import QtSelection.Geometry.Character.OrderedChartDeterminantDual
import QtSelection.Geometry.Character.HaimanSocleOfDualLine

/-!
# Relative duals from the punctual socles in bounded lengths
-/

noncomputable section

open AlgebraicGeometry
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Canonical Column CycleForm MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u

variable (K : Type u) [Field K] [Algebra ℚ K]

/-- The one-dimensional socle criterion for punctual geometric ordered
fibres in a specified length. -/
def punctualOrderedFiberSocleOneAt (n : ℕ) : Prop :=
  ∀ (D : FerrersIndex.{u} n)
    [Algebra (CoordinateRing K (ferrersWords D)) K]
    [IsScalarTower K (CoordinateRing K (ferrersWords D)) K]
    (hn : 0 < n) (c : K × K)
    (hCycle : (pointOfHom (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords D)) K)).cycleForm =
      orderedPointForm (fun _ : OrderedLabel.{u} n ↦ c)),
    Module.finrank K (orderedChartPunctualFiberSocle K K D hn c hCycle) = 1

/-- A relative dual line in length `n` gives the punctual socle condition
at that length. -/
theorem punctualOrderedFiberSocleOneAt_of_dualLines {n : ℕ} (hn : 0 < n)
    [Flat (isospectralToHilbert K hn)]
    (hDual : ∀ D : FerrersIndex.{u} n,
      Module.Flat (reducedOrderedChartRing K D)
        (affineAlgebraDual (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)) ∧
      ∀ p : PrimeSpectrum (reducedOrderedChartRing K D),
        Module.rankAtStalk
          (affineAlgebraDual (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)) p = 1) :
    punctualOrderedFiberSocleOneAt K n := by
  intro D _ _ h c hCycle
  let : Module.Flat (reducedOrderedChartRing K D)
      (affineAlgebraDual (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)) :=
    (hDual D).1
  exact orderedChartPunctualFiberSocle_finrank_one_of_dualLine K D h K (hDual D).2 c hCycle

variable [IsAlgClosed K]

/-- Disjoint-support induction for a family of length at most the given
bound uses punctual socles up to the same bound. -/
theorem planeFamily_orderedAlternation_perfect_of_punctualSocle_le {n N : ℕ}
    (hSocle : ∀ m ≤ N, punctualOrderedFiberSocleOneAt K m)
    (hn : 0 < n) (hnN : n ≤ N) (F : AffineFamily PlaneVar K n) :
    planeFamilyOrderedAlternationPerfect K F := by
  refine (planeFamily_punctual_disjoint_induction
    (fun m G ↦ m ≤ N → planeFamilyOrderedAlternationPerfect K G) ?_ ?_ n hn F) hnN
  · intro m _ G c hG hm h D _ _ DFamily
    have hCycle :
        (pointOfHom (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords D)) K)).cycleForm =
          orderedPointForm (fun _ : OrderedLabel.{u} m ↦ c) := by
      rw [← planeFamilyForm_chartAffineFamily, DFamily]
      exact hG
    exact (orderedChartPunctualFiber_existsUnique_perfectAlternate_iff_socle_isAlgClosed K D h
      c hCycle).mpr (hSocle m hm D h c hCycle)
  · intro r s hr hs G H hCop c q hG hH hSep hPG hPH hBound
    exact orderedAlternationDisjointTransfer_proved K r s hr hs G H hCop c q hG hH hSep
      (hPG (le_trans (Nat.le_add_right r s) hBound)) (hPH (le_trans (Nat.le_add_left s r) hBound))

variable {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n)

local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "Taut" => Plane (R := Chart) ⧸ orderedChartTautologicalIdeal K D
local notation "Reduced" => reducedOrderedChartRing K D
local notation "Det" => ⋀[Chart]^n Taut

/-- The descended determinant is perfect on a flat chart of length `n`
using punctual socles in lengths at most `n`. -/
theorem reducedOrderedChart_existsUnique_perfect_alternate_of_punctualSocle_le
    [Flat (isospectralToHilbert K hn)] (hSocle : ∀ m ≤ n, punctualOrderedFiberSocleOneAt K m) :
    ∃! a : Reduced →ₗ[Chart] Chart,
      a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D ∧
        Function.Bijective (splittingProductPairing a) := by
  let : Module.Flat Chart Reduced := reducedOrderedChartRing_flat_of_isospectralToHilbert_flat K D hn
  apply reducedOrderedChart_existsUnique_perfect_alternate_of_rationalPointPairings K D hn
  intro _ _
  let F : AffineFamily PlaneVar K n :=
    chartAffineFamily (IsScalarTower.toAlgHom K Chart K) (by simp)
  exact planeFamily_orderedAlternation_perfect_of_punctualSocle_le K hSocle hn le_rfl F hn D rfl

/-- The determinant dual of a flat chart of length `n` depends only on
punctual socles in lengths at most `n`. -/
def reducedOrderedChartDeterminantDualEquiv_of_punctualSocle_le
    [Flat (isospectralToHilbert K hn)] (hSocle : ∀ m ≤ n, punctualOrderedFiberSocleOneAt K m) :
    Reduced ⊗[Chart] Module.Dual Chart Det ≃ₗ[Reduced] affineAlgebraDual Chart Reduced :=
  reducedOrderedChartDeterminantDualEquiv_of_perfectAlternate K D hn
    (reducedOrderedChart_existsUnique_perfect_alternate_of_punctualSocle_le K D hn hSocle).exists

end QtSelection.Geometry.Character
