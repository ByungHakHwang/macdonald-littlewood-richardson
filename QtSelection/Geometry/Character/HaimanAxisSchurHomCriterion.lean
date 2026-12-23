import QtSelection.Geometry.Character.HaimanAxisKoszulTwistedSupport
import QtSelection.Geometry.Character.HaimanPositiveKoszulSupport

/-!
# The geometric Frobenius identity from positive Schur Hom vanishing

Flatness on the two Ferrers charts establishes the degree-zero support
bounds. In every positive degree it suffices to test the ordinary
label representation of the actual Koszul homology.
-/

noncomputable section

open CategoryTheory

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable
open scoped TauCeti.DominanceOrder

private abbrev parameterQ : QTFieldˣ := Units.mk0 qParameter qParameter_ne_zero
private abbrev parameterT : QTFieldˣ := Units.mk0 tParameter⁻¹ (inv_ne_zero tParameter_ne_zero)

variable (μ : YoungDiagram)

/-- Flatness on the original and transposed charts together with
Schur Hom vanishing in positive Koszul degrees implies that the Frobenius coordinates
of the actual monomial fibre are the modified Macdonald coordinates. -/
theorem monomialIsospectralFiberFrobeniusCoordinates_eq_modifiedMacdonaldCoords_of_positiveAxisSchurHom_eq_zero
    [Module.Flat (CoordinateRing QTField (ferrersWords (diagramFerrersIndex μ)))
      (reducedOrderedChartRing QTField (diagramFerrersIndex μ))]
    [Module.Flat (CoordinateRing QTField (ferrersWords (diagramFerrersIndex μ.transpose)))
      (reducedOrderedChartRing QTField (diagramFerrersIndex μ.transpose))]
    (hμ : 0 < μ.card) {N : ℕ} (hN : μ.card ≤ N)
    (hHom : ∀ axis r, r ∈ Finset.range (μ.card + 1) → 0 < r → ∀ q : μ.card.Partition,
      ¬(if axis then (μ.toPartition rfl).conjugate else μ.toPartition rfl) ≤ q →
      Module.finrank QTField (monomialAxisKoszulSchurTestRepresentation μ hN q ⟶
        monomialAxisKoszulHomologyFDRep QTField μ hμ axis r) = 0) :
    monomialIsospectralFiberFrobeniusCoordinates QTField μ hμ qParameter tParameter⁻¹ =
      modifiedMacdonaldCoords hN (μ.toPartition rfl) := by
  apply monomialIsospectralFiberFrobeniusCoordinates_eq_modifiedMacdonaldCoords_of_positiveKoszulSupport μ hμ hN
  intro axis r hr htop
  exact monomialAxisKoszulHomologyFrobenius_mem_upperSchurSpan_of_schurHom_eq_zero
    μ hμ parameterQ parameterT axis r hN _
    (hHom axis r (Finset.mem_range.mpr (Nat.lt_succ_of_le htop)) hr)

end QtSelection.Geometry.Character
