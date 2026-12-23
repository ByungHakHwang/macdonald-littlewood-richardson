import QtSelection.Geometry.Canonical.DeterminantProductDual
import QtSelection.Geometry.Character.OrderedChartDeterminantAlternateOverlap
import QtSelection.Geometry.MonomialChart.Representable.OverlapDeterminantTransport

/-!
# The ordered determinant pairing on the common quotient algebra
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Canonical MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u

set_option quotPrecheck false
set_option maxHeartbeats 1300000

set_option hygiene false
local notation "CD" => CoordinateRing K (ferrersWords D)
local notation "CE" => CoordinateRing K (ferrersWords E)
local notation "f" => IsScalarTower.toAlgHom K CD T
local notation "g" => IsScalarTower.toAlgHom K CE T
local notation "ID" => (homEquivChartIdeal (f)).val
local notation "IE" => (homEquivChartIdeal (g)).val
local notation "WD" => ⋀[T]^n (Plane (R := T) ⧸ ID)
local notation "QE" => Plane (R := T) ⧸ IE
local notation "QD" => Plane (R := T) ⧸ ID
local notation "i" => orderedChartFiberOverlapEquiv K D E hn T h
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] {n : ℕ}
  (D E : FerrersIndex.{u} n) (hn : 0 < n) (T : Type u) [CommRing T] [Algebra K T]
  [Algebra (CoordinateRing K (ferrersWords D)) T] [Algebra (CoordinateRing K (ferrersWords E)) T]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) T]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) T]

variable (h : Spec.algebraMap (CoordinateRing K (ferrersWords D)) T ≫ ferrersChartInclusion K hn D =
  Spec.algebraMap (CoordinateRing K (ferrersWords E)) T ≫ ferrersChartInclusion K hn E)

/-- The determinant-dual product pairing on the actual common ordered
family is independent of its Ferrers chart. The functional is transported
by the exterior power of the canonical equality of the quotient ideals. -/
theorem orderedChartDeterminantProductDual_overlap_eval
    (a : reducedOrderedChartRing K D →ₗ[CD] CD)
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D)
    (b : reducedOrderedChartRing K E →ₗ[CE] CE)
    (hb : b.comp (orderedChartTautologicalQuotientAlgHom K E hn).toLinearMap = orderedChartAlternate K E)
    (ℓ : Module.Dual T WD) (x y : orderedChartFiberRing K E T) :
    let q : QE ≃ₐ[T] QD := Ideal.quotientEquivAlgOfEq T (orderedChartFiberOverlap_ideal_eq K D E hn T h)
    (determinantProductDual (orderedChartDeterminantAlternateInFrame K D T a) ((i) x ⊗ₜ[T] ℓ)).eval ((i) y) =
      (determinantProductDual (orderedChartDeterminantAlternateInFrame K E T b)
        (x ⊗ₜ[T] (ℓ.comp (exteriorPower.map n q.toLinearMap)))).eval y := by
  intro q
  have hq : chartIdealDeterminantTransition (ferrersWords D) (ferrersWords E) (f) Equiv.ulift (g) =
      exteriorPower.map n q.toLinearMap :=
    chartIdealDeterminantTransition_eq_exteriorMap (ferrersWords D) (ferrersWords E) (f) (g) Equiv.ulift
      (orderedChartFiberOverlap_ideal_eq K D E hn T h)
  rw [determinantProductDual_tmul_apply, determinantProductDual_tmul_apply, ← map_mul (i),
    orderedChartDeterminantAlternateInFrame_overlap K D E hn T h a ha b hb, hq]
  rfl

end QtSelection.Geometry.Character
