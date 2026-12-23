import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalStabilizer

/-!
# Cramer's rule in the actual ordered Ferrers chart

The determinant of labelled evaluations clears the denominators of the
tautological basis coefficients. The identities hold directly in the
reduced ordered chart without inverting that determinant.
-/

noncomputable section

open Matrix

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n)

local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Taut" => Plane (R := Chart) ⧸ orderedChartTautologicalIdeal S D
local notation "Reduced" => reducedOrderedChartRing S D
local notation "Basis" => orderedChartTautologicalBasis S D

/-- Rows are labels and columns are the distinguished tautological monomials. -/
def orderedChartEvaluationMatrix : Matrix (OrderedLabel.{u} n) (OrderedLabel.{u} n) Reduced :=
  Matrix.of (fun i j ↦ reducedOrderedChartLabelMap S D hn i (Basis j))

@[simp]
theorem orderedChartEvaluationMatrix_det :
    (orderedChartEvaluationMatrix S D hn).det = reducedOrderedChartVandermonde S D hn := by
  let f := orderedChartTautologicalQuotientAlgHom S D hn
  let M : Matrix (OrderedLabel.{u} n) (OrderedLabel.{u} n) (orderedChartLabelledRing S D) :=
    labelledPlaneEvaluationMatrix (orderedChartTautologicalIdeal S D) Basis
  have hM : orderedChartEvaluationMatrix S D hn = f.toRingHom.mapMatrix M := by
    ext i j
    rfl
  calc
    _ = (f.toRingHom.mapMatrix M).det := congrArg Matrix.det hM
    _ = f M.det := (RingHom.map_det f.toRingHom M).symm
    _ = _ := rfl

/-- The evaluations of a tautological element are its basis coefficients
multiplied by the evaluation matrix. -/
theorem orderedChartEvaluationMatrix_mulVec_repr (a : Taut) :
    orderedChartEvaluationMatrix S D hn *ᵥ (fun j ↦ algebraMap Chart Reduced ((Basis).repr a j)) =
      fun j ↦ reducedOrderedChartLabelMap S D hn j a := by
  let b := Basis
  funext i
  let ev := reducedOrderedChartLabelMap S D hn i
  change (∑ j, ev (b j) * algebraMap Chart Reduced (b.repr a j)) = ev a
  calc
    _ = ev (∑ j, b.repr a j • b j) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, Algebra.smul_def]
      exact mul_comm _ _
    _ = ev a := congrArg ev (b.sum_repr a)

/-- Replacing column `j` by the evaluations of `a` gives the original
determinant multiplied by the `j`-th tautological basis coefficient. -/
theorem orderedChartVandermonde_mul_repr (a : Taut) (j : OrderedLabel.{u} n) :
    reducedOrderedChartVandermonde S D hn * algebraMap Chart Reduced ((Basis).repr a j) =
      ((orderedChartEvaluationMatrix S D hn).updateCol j
        (fun i ↦ reducedOrderedChartLabelMap S D hn i a)).det := by
  let E := orderedChartEvaluationMatrix S D hn
  let w (i : OrderedLabel.{u} n) := algebraMap Chart Reduced ((Basis).repr a i)
  have h : E.cramer (E *ᵥ w) = E.det • w := by
    rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  rw [orderedChartEvaluationMatrix_mulVec_repr S D hn] at h
  have hj := congrFun h j
  rw [cramer_apply, Pi.smul_apply, smul_eq_mul, orderedChartEvaluationMatrix_det] at hj
  exact hj.symm

end QtSelection.Geometry.MonomialChart.Atlas
