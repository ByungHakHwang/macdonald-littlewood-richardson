import QtSelection.Geometry.Character.HaimanAxisKoszulSupport

/-!
# Schur support from the coordinate Koszul homology

This gives the geometric input for the general fixed-point Frobenius identity, in
the form of a support test on actual complexes.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas

private instance : Infinite QTField :=
  Infinite.of_injective (fun r : ℚ ↦ algebraMap QTPolynomial QTField (MvPolynomial.C r))
    ((IsFractionRing.injective QTPolynomial QTField).comp (MvPolynomial.C_injective (Fin 2) ℚ))

private def horizontalParameter : QTFieldˣ := Units.mk0 qParameter qParameter_ne_zero
private def verticalParameter : QTFieldˣ := Units.mk0 tParameter⁻¹ (inv_ne_zero tParameter_ne_zero)

variable (μ : YoungDiagram)

local notation "C" => monomialAxisKoszulComplex QTField μ
local notation "F" => monomialIsospectralFiberRing QTField μ

/-- The Schur support of the actual coordinate Koszul homology implies
the fixed-point Frobenius identity for the diagram. -/
theorem monomialIsospectralFiberFrobeniusCoordinates_eq_modifiedMacdonaldCoords_of_axisKoszulSupport
    (hμ : 0 < μ.card) {N : ℕ} (hN : μ.card ≤ N)
    (A : ∀ axis : Bool, Equiv.Perm (OrderedLabel.{0} μ.card) → (C axis).Action)
    (hAction : ∀ axis σ r, (A axis σ).term r =
      monomialAxisKoszulTermMap QTField μ hμ horizontalParameter verticalParameter axis σ r)
    (hSupport : ∀ axis r, r ∈ Finset.range (μ.card + 1) →
      powerSumVectorExpansion N (monomialAxisKoszulHomologyCoordinates QTField μ (C axis) (A axis) r) ∈
        upperSchurSpan hN (if axis then (μ.toPartition rfl).conjugate else μ.toPartition rfl)) :
    monomialIsospectralFiberFrobeniusCoordinates QTField μ hμ qParameter tParameter⁻¹ =
      modifiedMacdonaldCoords hN (μ.toPartition rfl) := by
  let _ : Module.Finite QTField F := monomialIsospectralFiberRing_finite QTField μ hμ
  let _ : ∀ r, FiniteDimensional QTField (monomialAxisKoszulTerm QTField μ r) :=
    fun r ↦ Module.Finite.tensorProduct (R := QTField) (M := F)
      (N := Koszul.grade QTField (OrderedLabel.{0} μ.card) r)
  have h (axis : Bool) := monomialAxisKoszul_schurSupport μ (C axis) (A axis) hμ
    horizontalParameter verticalParameter axis hN
    (if axis then (μ.toPartition rfl).conjugate else μ.toPartition rfl)
    (fun σ r ↦ congrArg (LinearMap.trace QTField (monomialAxisKoszulTerm QTField μ r)) (hAction axis σ r))
    (monomialAxisKoszulComplex_differential_top QTField μ (C axis)) (hSupport axis)
  apply monomialIsospectralFiberFrobeniusCoordinates_eq_modifiedMacdonaldCoords_of_schurSupport μ hμ hN
  · exact h false
  · exact h true

end QtSelection.Geometry.Character
