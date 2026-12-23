import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberScaling
import QtSelection.Geometry.Punctual.OrderedChartSignFrame

/-!
# Torus weight of the Ferrers evaluation determinant
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable MvPolynomial

universe u


variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing S D

private def reducedOrderedChartScalar : S →+* Reduced :=
  (algebraMap Chart Reduced).comp (algebraMap S Chart)

local notation "scalar" => reducedOrderedChartScalar S D

private theorem orderedProjection_constant (c : S) :
    orderedProjectionRingHom S D (C c) = scalar c := by
  have h := orderedChartCoefficient_relation S D
    (algebraMap S (MvPolynomial (CycleIndex.{u} n) S) c)
  rw [AlgHom.commutes, AlgHom.commutes, MvPolynomial.algebraMap_eq] at h
  exact congrArg (Ideal.Quotient.mk (nilradical (orderedChartRing S D))) h.symm

private theorem reducedOrderedChartScale_axisCoordinate (a b : Sˣ) (i : OrderedLabel.{u} n) (j : Bool) :
    reducedOrderedChartScale S D a b (reducedOrderedChartAxisCoordinate S D i j) =
      scalar (CycleForm.pencilWeights (a : S) (b : S) j) *
        reducedOrderedChartAxisCoordinate S D i j := by
  change reducedOrderedChartScale S D a b (orderedProjectionRingHom S D (X (i, j))) = _
  rw [reducedOrderedChartScale_ordered, orderedScale_X, Algebra.smul_def,
    MvPolynomial.algebraMap_eq, map_mul, orderedProjection_constant]
  rfl

/-- Rescaling the ordered coordinates acts on the evaluation determinant
with horizontal and vertical exponents given by the sums of the Ferrers monomial exponents. -/
theorem reducedOrderedChartScale_vandermonde (hn : 0 < n) (a b : Sˣ) :
    reducedOrderedChartScale S D a b (reducedOrderedChartVandermonde S D hn) =
      algebraMap S Chart
        ((a : S) ^ (∑ j, (ferrersWords D j).1) * (b : S) ^ (∑ j, (ferrersWords D j).2)) •
          reducedOrderedChartVandermonde S D hn := by
  let M := reducedOrderedChartFerrersEvaluation S D
  let w (j : OrderedLabel.{u} n) := (a : S) ^ (ferrersWords D j).1 * (b : S) ^ (ferrersWords D j).2
  let f := reducedOrderedChartScale S D a b
  have hM : f.mapMatrix M = Matrix.of (fun i j ↦ scalar (w j) * M i j) := by
    ext i j
    change f (M i j) = scalar (w j) * M i j
    simp only [M, f, w, reducedOrderedChartFerrersEvaluation, Matrix.of_apply, map_mul, map_pow,
      reducedOrderedChartScale_axisCoordinate, CycleForm.pencilWeights, Bool.false_eq_true,
      ite_false, ite_true, mul_pow]
    ac_rfl
  rw [reducedOrderedChartVandermonde_eq_det_ferrersEvaluation, Algebra.smul_def]
  change f M.det =
    scalar ((a : S) ^ (∑ j, (ferrersWords D j).1) * (b : S) ^ (∑ j, (ferrersWords D j).2)) * M.det
  have hw : ∏ j, w j =
      (a : S) ^ (∑ j, (ferrersWords D j).1) * (b : S) ^ (∑ j, (ferrersWords D j).2) := by
    dsimp only [w]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  rw [f.map_det, hM, Matrix.det_mul_row, ← map_prod, hw]

end QtSelection.Geometry.MonomialChart.Atlas
