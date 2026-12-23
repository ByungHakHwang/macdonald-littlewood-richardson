import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.AlternantBlowupChart

/-!
# Transition determinants of the alternating blowup charts
-/

noncomputable section

open Matrix

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n)

local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "A" => reducedOrderedChartRing S D
local notation "J" => orderedChartTautologicalIdeal S D

/-- The numerator alternant for a second monomial list is the distinguished
alternant times the usual Hilbert chart transition determinant. -/
theorem reducedOrderedChartVandermonde_mul_overlapDeterminant (w : OrderedLabel.{u} n → ℕ × ℕ) :
    reducedOrderedChartVandermonde S D hn *
      algebraMap Chart A (overlapDeterminant S (ferrersWords D) w) =
        reducedOrderedChartOrderedHom S D (orderedPolynomialAlternant S w) := by
  let P := pointOfHom (AlgHom.id S Chart)
  let T := P.transitionMatrix w
  let E := orderedChartEvaluationMatrix S D hn
  let F : Matrix (OrderedLabel.{u} n) (OrderedLabel.{u} n) A :=
    Matrix.of fun i j ↦ reducedOrderedChartLabelMap S D hn i
      (Ideal.Quotient.mk J (MonomialChart.word (w j)))
  have hT (i j : OrderedLabel.{u} n) :
      (orderedChartTautologicalBasis S D).repr
        (Ideal.Quotient.mk J (MonomialChart.word (w j))) i = T i j := by
    rw [ferrersBasis_repr_eq_universalOrbit S D]
    exact congrFun (P.quotientEquiv_mk_word w j) i
  have hF : E * (algebraMap Chart A).mapMatrix T = F := by
    apply Matrix.ext
    intro i j
    have h := congrFun (orderedChartEvaluationMatrix_mulVec_repr S D hn
      (Ideal.Quotient.mk J (MonomialChart.word (w j)))) i
    simp only [Matrix.mulVec, dotProduct, hT] at h
    exact h
  rw [reducedOrderedChartOrderedHom_alternant S D hn]
  change reducedOrderedChartVandermonde S D hn * algebraMap Chart A T.det = F.det
  rw [← hF, Matrix.det_mul, orderedChartEvaluationMatrix_det, RingHom.map_det]

variable (K : Type u) [Field K] [Algebra ℚ K]

end QtSelection.Geometry.MonomialChart.Atlas
