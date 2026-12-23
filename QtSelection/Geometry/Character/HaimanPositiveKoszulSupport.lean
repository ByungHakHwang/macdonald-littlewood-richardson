import QtSelection.Geometry.Character.HaimanAxisKoszulZeroSupport
import QtSelection.Geometry.Character.HaimanAxisKoszulVerticalZeroSupport

/-!
# The Haiman support criterion in positive Koszul degrees

The degree-zero conditions follow from the weighted Tanisaki quotient
identifications and the two corresponding chart flatness assumptions.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

variable (μ : YoungDiagram)

/-- For flat ordered charts of the diagram and its transpose, the Haiman
character identity follows from the Schur bounds in positive Koszul degrees. -/
theorem monomialIsospectralFiberFrobeniusCoordinates_eq_modifiedMacdonaldCoords_of_positiveKoszulSupport
    [Module.Flat (CoordinateRing QTField (ferrersWords (diagramFerrersIndex μ)))
      (reducedOrderedChartRing QTField (diagramFerrersIndex μ))]
    [Module.Flat (CoordinateRing QTField (ferrersWords (diagramFerrersIndex μ.transpose)))
      (reducedOrderedChartRing QTField (diagramFerrersIndex μ.transpose))]
    (hμ : 0 < μ.card) {N : ℕ} (hN : μ.card ≤ N)
    (hSupport : ∀ axis r, 0 < r → r ≤ μ.card →
      powerSumVectorExpansion N (monomialAxisKoszulFrobeniusCoordinates μ hμ axis r) ∈
        upperSchurSpan hN (if axis then (μ.toPartition rfl).conjugate else μ.toPartition rfl)) :
    monomialIsospectralFiberFrobeniusCoordinates QTField μ hμ qParameter tParameter⁻¹ =
      modifiedMacdonaldCoords hN (μ.toPartition rfl) := by
  apply monomialIsospectralFiberFrobeniusCoordinates_eq_modifiedMacdonaldCoords_of_koszulSupport μ hμ hN
  intro axis r hr
  cases r with
  | zero =>
      cases axis
      · exact monomialAxisKoszulHorizontalZeroFrobenius_mem_upperSchurSpan μ hμ hN
      · exact monomialAxisKoszulVerticalZeroFrobenius_mem_upperSchurSpan μ hμ hN
  | succ r =>
      exact hSupport axis (r + 1) (Nat.zero_lt_succ _) (Nat.le_of_lt_succ (Finset.mem_range.mp hr))

end QtSelection.Geometry.Character
