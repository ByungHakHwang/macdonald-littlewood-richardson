import QtSelection.Geometry.Punctual.CurvilinearOrigin
import QtSelection.Geometry.Punctual.OriginChartDimension
import QtSelection.Geometry.Punctual.OriginDimension

/-!
# Upper bound for the punctual Hilbert scheme
-/

namespace QtSelection.Geometry.MonomialChart.Atlas

open Punctual

universe u

/-- The actual punctual Hilbert–Chow fibre of positive length `n` has
dimension at most `n-1` over a characteristic-zero field. -/
theorem topologicalKrullDim_punctualHilbert_le (K : Type u) [Field K] [CharZero K]
    {n : ℕ} (hn : 0 < n) : topologicalKrullDim (punctualHilbert K hn) ≤ (n - 1 : ℕ) := by
  let hInfinite : Infinite K := Infinite.of_injective (fun m : ℕ ↦ (m : K)) Nat.cast_injective
  rw [punctualHilbert_topologicalKrullDim_eq_iSup_cycleCharts K hn]
  exact iSup_le (ringKrullDim_punctualCycleChart_le K hn)

/-- The punctual Hilbert scheme of positive length `n` in the plane has
dimension `n-1` over a characteristic-zero field. -/
theorem topologicalKrullDim_punctualHilbert_eq (K : Type u) [Field K] [CharZero K]
    {n : ℕ} (hn : 0 < n) : topologicalKrullDim (punctualHilbert K hn) = (n - 1 : ℕ) := by
  exact le_antisymm (topologicalKrullDim_punctualHilbert_le K hn)
    (punctualHilbert_topologicalKrullDim_ge K hn)

end QtSelection.Geometry.MonomialChart.Atlas
