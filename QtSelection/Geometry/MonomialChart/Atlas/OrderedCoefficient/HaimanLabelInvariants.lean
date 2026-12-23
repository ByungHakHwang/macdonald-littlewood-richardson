import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalIntegral
import QtSelection.Geometry.MonomialChart.Atlas.PlaneIntegral

/-!
# The tautological algebra is the label stabilizer invariant algebra

Haiman's label identification on every Ferrers chart over an algebraically
closed characteristic-zero field, including affine base change of evaluation.
-/

universe u

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart Representable

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n)

local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "Taut" => Plane (R := Chart) ⧸ orderedChartTautologicalIdeal K D
local notation "Reduced" => reducedOrderedChartRing K D

/-- Evaluation at a label identifies the tautological algebra with the
invariants of the stabilizer of that label. -/
def reducedOrderedChartLabelEquivStabilizer_charZero (i : OrderedLabel.{u} n) :
    Taut ≃ₐ[Chart] reducedOrderedChartStabilizerSubalgebra K D i :=
  reducedOrderedChartLabelEquivStabilizer_of_isIntegral K D hn i

@[simp]
theorem coe_reducedOrderedChartLabelEquivStabilizer_charZero_apply (i : OrderedLabel.{u} n) (a : Taut) :
    (reducedOrderedChartLabelEquivStabilizer_charZero K D hn i a : Reduced) =
      reducedOrderedChartLabelMap K D hn i a := rfl

/-- Evaluating at any one label after any affine base change has kernel
equal to the corresponding family ideal. -/
theorem orderedChartFiberLabelEval_ker (hn : 0 < n)
    (T : Type u) [CommRing T] [Algebra K T] [Algebra Chart T] [IsScalarTower K Chart T]
    (i : OrderedLabel.{u} n) :
    RingHom.ker (orderedChartFiberLabelEval K D T i).toRingHom =
      (homEquivChartIdeal (IsScalarTower.toAlgHom K Chart T)).val :=
  orderedChartFiberLabelEval_ker_of_isIntegral K D hn T i

/-- The sign summand is a free line with the evaluation determinant as basis. -/
theorem reducedOrderedChart_isSign_iff_existsUnique (x : Reduced) :
    (∀ σ : Equiv.Perm (OrderedLabel.{u} n),
      reducedOrderedChartRelabel K D σ x = Equiv.Perm.sign σ • x) ↔
    ∃! r : Chart, x = r • reducedOrderedChartVandermonde K D hn :=
  reducedOrderedChart_isSign_iff_existsUnique_of_isIntegral K D hn x

/-- The tautological determinant functional descends through the actual
reduced ordered quotient. -/
theorem reducedOrderedChart_alternate_descends_charZero :
    ∃ a : Reduced →ₗ[Chart] Chart,
      a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D := by
  let : IsDomain Chart := ferrersChart_isDomain_of_isIntegral K D hn
  exact reducedOrderedChart_alternate_descends K D hn
    (reducedOrderedChartVandermonde_faithful_of_domain_grid K D hn)

end QtSelection.Geometry.MonomialChart.Atlas
