import QtSelection.Geometry.Character.OrderedChartRelativeDualFunctional

/-!
# Equality of the actual smaller relative duals on the common ordered chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Canonical MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

set_option hygiene false
local notation "B" => CoordinateRing K (ferrersWords D)
local notation "f" => IsScalarTower.toAlgHom K B T
local notation "QD" => Plane (R := T) ⧸ (homEquivChartIdeal (f)).val
local notation "DD" => ⋀[T]^n (QD)
local notation "v" => Ideal.quotientEquivAlgOfEq T (orderedChartFiberOverlap_ideal_eq K D E hn T h)
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]
  {n : ℕ} (D E : FerrersIndex.{u} n) (hn : 0 < n) (T : Type u) [CommRing T]
  [Algebra K T] [Algebra (CoordinateRing K (ferrersWords D)) T]
  [Algebra (CoordinateRing K (ferrersWords E)) T]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) T]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) T]
  [Flat (isospectralToHilbert K hn)]
  [Module.Projective (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [Module.Finite (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [Module.Projective (CoordinateRing K (ferrersWords E)) (reducedOrderedChartRing K E)]
  [Module.Finite (CoordinateRing K (ferrersWords E)) (reducedOrderedChartRing K E)]

variable (h : Spec.algebraMap (CoordinateRing K (ferrersWords D)) T ≫ ferrersChartInclusion K hn D =
    Spec.algebraMap (CoordinateRing K (ferrersWords E)) T ≫ ferrersChartInclusion K hn E)

local notation "u" => orderedChartFiberOverlapEquiv K D E hn T h

/-- The two native smaller relative-dual evaluations agree on the common
ordered affine algebra, with the dual determinant transported by the actual
equality of family quotients. -/
theorem orderedChartCoefficientRelativeDualEquiv_overlap_eval
    (hSocle : ∀ m ≤ n, punctualOrderedFiberSocleOneAt K m)
    (ℓ : Dual T DD) (a : orderedChartFiberRing K E T) :
    (orderedChartCoefficientRelativeDualEquiv K D hn T hSocle
      (1 ⊗ₜ[T] ℓ)).eval ((u) a) =
    (orderedChartCoefficientRelativeDualEquiv K E hn T hSocle
      (1 ⊗ₜ[T] ℓ.comp (exteriorPower.map n (v).toLinearMap))).eval a := by
  rw [orderedChartCoefficientRelativeDualEquiv_eval, orderedChartCoefficientRelativeDualEquiv_eval]
  have hCompare := orderedChartDeterminantProductDual_overlap_eval K D E hn T h
    (reducedOrderedChartDescendedAlternate K D hn)
    (reducedOrderedChartDescendedAlternate_comp K D hn)
    (reducedOrderedChartDescendedAlternate K E hn)
    (reducedOrderedChartDescendedAlternate_comp K E hn)
    ℓ 1 a
  simpa only [determinantProductDual_tmul_apply, map_one, one_mul] using hCompare

end QtSelection.Geometry.Character
