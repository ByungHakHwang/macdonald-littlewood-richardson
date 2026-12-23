import QtSelection.Geometry.Character.OrderedDeterminantScaling

/-!
# Ordered coordinate scaling over a moving base
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable MvPolynomial

universe u


variable (K : Type u) [Field K] {n : ℕ} (D : FerrersIndex.{u} n)
variable (R : Type u) [CommRing R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]

local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing K D
local notation "Fiber" => orderedChartFiberRing K D R

variable (a b : Kˣ) (σ : R →+* R)
variable (h : σ.comp (algebraMap (CoordinateRing K (ferrersWords D)) R) =
  (algebraMap (CoordinateRing K (ferrersWords D)) R).comp (chartScale K (ferrersWords D) a b).toRingHom)

private theorem reducedOrderedChartScale_comp_chart :
    (reducedOrderedChartScale K D a b).comp (algebraMap Chart Reduced) =
      (algebraMap Chart Reduced).comp (chartScale K (ferrersWords D) a b).toRingHom :=
  RingHom.ext (reducedOrderedChartScale_chart K D a b)

/-- Scaling the ordered coordinates and moving the base together gives
the semilinear ring map on the actual ordered chart algebra. -/
def orderedChartFiberScaleOver : Fiber →+* Fiber :=
  Algebra.TensorProduct.mapRingHom (chartScale K (ferrersWords D) a b).toRingHom
    σ (reducedOrderedChartScale K D a b) h (reducedOrderedChartScale_comp_chart K D a b)

@[simp]
theorem orderedChartFiberScaleOver_tmul (r : R) (z : Reduced) :
    orderedChartFiberScaleOver K D R a b σ h (r ⊗ₜ[Chart] z) =
      σ r ⊗ₜ[Chart] reducedOrderedChartScale K D a b z :=
  Algebra.TensorProduct.mapRingHom_tmul ..

@[simp]
theorem orderedChartFiberScaleOver_algebraMap (r : R) :
    orderedChartFiberScaleOver K D R a b σ h (algebraMap R Fiber r) = algebraMap R Fiber (σ r) := by
  change orderedChartFiberScaleOver K D R a b σ h (r ⊗ₜ[Chart] (1 : Reduced)) =
    σ r ⊗ₜ[Chart] (1 : Reduced)
  rw [orderedChartFiberScaleOver_tmul, map_one]

theorem orderedChartFiberScaleOver_projection (p : OrderedCoordinateRing K n) :
    orderedChartFiberScaleOver K D R a b σ h (orderedChartFiberProjectionRingHom K D R p) =
      orderedChartFiberProjectionRingHom K D R (orderedScale (a : K) (b : K) n p) := by
  change orderedChartFiberScaleOver K D R a b σ h (1 ⊗ₜ[Chart] orderedProjectionRingHom K D p) = _
  rw [orderedChartFiberScaleOver_tmul, map_one, reducedOrderedChartScale_ordered]
  rfl

variable [Algebra K R] [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]

private theorem pencilWeights_map (x y : K) (j : Bool) :
    algebraMap K R (CycleForm.pencilWeights x y j) =
      CycleForm.pencilWeights (algebraMap K R x) (algebraMap K R y) j := by
  cases j <;> rfl

/-- The coordinate functions of the ordered chart have the two prescribed
weights under the semilinear scaling map. -/
theorem orderedChartFiberScaleOver_coordinate (i : OrderedLabel.{u} n × Bool) :
    orderedChartFiberScaleOver K D R a b σ h (orderedChartFiberCoordinate K D R i) =
      CycleForm.pencilWeights (algebraMap K R (a : K)) (algebraMap K R (b : K)) i.2 •
        orderedChartFiberCoordinate K D R i := by
  rw [← orderedChartFiberProjectionRingHom_X, orderedChartFiberScaleOver_projection, orderedScale_X,
    Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, orderedChartFiberProjectionRingHom_C,
    orderedChartFiberProjectionRingHom_X, ← Algebra.smul_def, pencilWeights_map]

/-- The exact evaluation-determinant weight over the moving chart base. -/
theorem orderedChartFiberScaleOver_signVector (hn : 0 < n) :
    orderedChartFiberScaleOver K D R a b σ h (orderedChartBaseChangeSignVector K D hn R) =
      (algebraMap K R (a : K) ^ (∑ j, (ferrersWords D j).1) *
        algebraMap K R (b : K) ^ (∑ j, (ferrersWords D j).2)) •
          orderedChartBaseChangeSignVector K D hn R := by
  let z := reducedOrderedChartVandermonde K D hn
  let w : K := (a : K) ^ (∑ j, (ferrersWords D j).1) * (b : K) ^ (∑ j, (ferrersWords D j).2)
  let ι : Reduced →ₐ[Chart] Fiber := Algebra.TensorProduct.includeRight
  rw [← map_pow, ← map_pow, ← map_mul]
  change orderedChartFiberScaleOver K D R a b σ h (1 ⊗ₜ[Chart] z) =
    algebraMap K R w • (1 ⊗ₜ[Chart] z)
  rw [orderedChartFiberScaleOver_tmul, map_one, reducedOrderedChartScale_vandermonde]
  change ι (algebraMap K Chart w • z) = algebraMap K R w • ι z
  rw [map_smul]
  calc
    _ = w • ι z := IsScalarTower.algebraMap_smul Chart w _
    _ = _ := (IsScalarTower.algebraMap_smul R w _).symm

end QtSelection.Geometry.MonomialChart.Atlas
