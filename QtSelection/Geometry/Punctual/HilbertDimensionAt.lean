import QtSelection.Geometry.Punctual.HilbertDimension
import QtSelection.Geometry.Punctual.TranslateFiber

/-!
# The dimension of a punctual fibre at an arbitrary centre
-/

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

/-- Every length `n` punctual Hilbert–Chow fibre supported at one point of
the plane has dimension `n-1` over a characteristic-zero field. -/
theorem topologicalKrullDim_punctualHilbertAt_eq (K : Type u) [Field K] [CharZero K]
    {n : ℕ} (hn : 0 < n) (c : K × K) :
    topologicalKrullDim (punctualHilbertAt K hn c) = (n - 1 : ℕ) := by
  rw [topologicalKrullDim_punctualHilbertAt_eq_origin K hn c,
    topologicalKrullDim_punctualHilbert_eq K hn]

end QtSelection.Geometry.MonomialChart.Atlas
