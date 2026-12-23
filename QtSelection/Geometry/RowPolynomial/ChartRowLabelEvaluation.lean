import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalFiberKernel
import QtSelection.Geometry.AffineFamily.ResidualSocleCoordinates

/-!
# Label evaluations of the base-changed tautological generators
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart

universe u

variable (K : Type u) [CommRing K] {n : ℕ} (D : FerrersIndex.{u} n)
variable (R : Type u) [CommRing R] [Algebra (CoordinateRing K (ferrersWords D)) R]

local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "I" => orderedChartTautologicalIdeal K D

/-- The base-changed tautological label map evaluates polynomials in the
actual ordered chart, with the coefficients extended to the new base. -/
theorem reducedOrderedChartLabelMapBaseChange_one_tmul_mk
    (hn : 0 < n) (i : OrderedLabel.{u} n) (p : Plane (R := Chart)) :
    reducedOrderedChartLabelMapBaseChange K D R hn i (1 ⊗ₜ[Chart] Ideal.Quotient.mk I p) =
      orderedChartFiberLabelEval K D R i (MvPolynomial.map (algebraMap Chart R) p) := by
  have h := DFunLike.congr_fun (orderedChartFiberLabelEval_factor K D R hn i)
    (MvPolynomial.map (algebraMap Chart R) p)
  let e := AffineFamily.quotientBaseChangeEquiv (S := R) I
  change _ = reducedOrderedChartLabelMapBaseChange K D R hn i
    (e.symm (Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap Chart R) p))) at h
  rw [← AffineFamily.quotientBaseChangeEquiv_one_tmul_mk I p] at h
  simpa only [e, AlgEquiv.symm_apply_apply] using h.symm

/-- The two tautological coordinate generators map to the corresponding
horizontal and vertical variables at the chosen label. -/
@[simp] theorem reducedOrderedChartLabelMapBaseChange_one_tmul_X
    (hn : 0 < n) (i : OrderedLabel.{u} n) (v : PlaneVar) :
    reducedOrderedChartLabelMapBaseChange K D R hn i
      (1 ⊗ₜ[Chart] Ideal.Quotient.mk I (MvPolynomial.X v)) =
        orderedChartFiberCoordinate K D R (i, match v with | .x => false | .y => true) := by
  rw [reducedOrderedChartLabelMapBaseChange_one_tmul_mk, MvPolynomial.map_X]
  cases v <;> simp only [orderedChartFiberLabelEval, MvPolynomial.aeval_X]

end QtSelection.Geometry.MonomialChart.Atlas
