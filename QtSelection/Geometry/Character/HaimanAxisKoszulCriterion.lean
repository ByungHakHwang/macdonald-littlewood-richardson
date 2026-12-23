import QtSelection.Geometry.Character.HaimanAxisKoszulAction
import QtSelection.Geometry.Character.HaimanAxisKoszulActualSupport

/-!
# The homological support criterion for the actual fixed-point character
-/

noncomputable section

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas

private instance : Infinite QTField :=
  Infinite.of_injective (fun r : ℚ ↦ algebraMap QTPolynomial QTField (MvPolynomial.C r))
    ((IsFractionRing.injective QTPolynomial QTField).comp (MvPolynomial.C_injective (Fin 2) ℚ))

variable (μ : YoungDiagram) (hμ : 0 < μ.card)

private abbrev parameterQ : QTFieldˣ := Units.mk0 qParameter qParameter_ne_zero
private abbrev parameterT : QTFieldˣ := Units.mk0 tParameter⁻¹ (inv_ne_zero tParameter_ne_zero)

/-- The Frobenius coordinates on each homology of the actual axis complex
with the weights `q` and `t⁻¹`. -/
def monomialAxisKoszulFrobeniusCoordinates (axis : Bool) (r : ℕ) : μ.card.Partition → QTField :=
  monomialAxisKoszulHomologyCoordinates QTField μ (monomialAxisKoszulComplex QTField μ axis)
    (monomialAxisKoszulAction QTField μ hμ parameterQ parameterT axis) r

/-- The two Schur bounds on actual coordinate homology imply the geometric
Frobenius character identity. -/
theorem monomialIsospectralFiberFrobeniusCoordinates_eq_modifiedMacdonaldCoords_of_koszulSupport
    {N : ℕ} (hN : μ.card ≤ N)
    (hSupport : ∀ axis r, r ∈ Finset.range (μ.card + 1) →
      powerSumVectorExpansion N (monomialAxisKoszulFrobeniusCoordinates μ hμ axis r) ∈
        upperSchurSpan hN (if axis then (μ.toPartition rfl).conjugate else μ.toPartition rfl)) :
    monomialIsospectralFiberFrobeniusCoordinates QTField μ hμ qParameter tParameter⁻¹ =
      modifiedMacdonaldCoords hN (μ.toPartition rfl) :=
  monomialIsospectralFiberFrobeniusCoordinates_eq_modifiedMacdonaldCoords_of_axisKoszulSupport
    μ hμ hN (fun axis ↦ monomialAxisKoszulAction QTField μ hμ parameterQ parameterT axis)
    (fun _ _ _ ↦ rfl) hSupport

end QtSelection.Geometry.Character
