import QtSelection.LR.Horn.Spectra.TwoBlockWalls

/-!
# Two-block spectra along a connected family

Positive two-block output lists can move within each component of the
complement of the unpadded partial-trace walls.
-/

noncomputable section

open scoped Topology
open Filter

namespace QtSelection.LR.Horn

variable {r₁ r₂ : ℕ}

/-- For a connected family of positive two-block output spectra avoiding the
unpadded partial-trace walls, realization at one point implies realization
throughout the family with both input lists held fixed. -/
theorem twoBlockSpectra_of_connected_family {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ} {γ : X → Fin (r₁ + r₂) → ℝ}
    (hContinuity : Continuous γ) (hTrace : ∀ x, TraceCondition α β (γ x))
    (hSorted : ∀ x, Antitone (γ x)) (hPos : ∀ x i, 0 < γ x i)
    (hNo : ∀ x, ¬ HasTwoBlockAdditivePartialTraces α β (γ x))
    {x₀ : X} (h₀ : TwoBlockSpectra α β (γ x₀)) :
    ∀ x, TwoBlockSpectra α β (γ x) := by
  let R : Set X := {x | TwoBlockSpectra α β (γ x)}
  have hRClosed : IsClosed R :=
    (isClosed_twoBlockSpectra r₁ r₂).preimage
      (continuous_const.prodMk (continuous_const.prodMk hContinuity))
  have hROpen : IsOpen R := isOpen_iff_mem_nhds.mpr fun x hx ↦ by
    have hReal : TwoBlockSpectra α β (γ x) := hx
    have hLocal : ∀ᶠ s in 𝓝[{s | TraceCondition α β s}] (γ x),
        Antitone s → TwoBlockSpectra α β s := by
      by_contra hBoundary
      exact hNo x (hReal.hasTwoBlockAdditivePartialTraces_of_boundary (hPos x) hBoundary)
    have ht : Tendsto γ (𝓝 x) (𝓝[{s | TraceCondition α β s}] (γ x)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ hContinuity.continuousAt
        (Filter.Eventually.of_forall hTrace)
    filter_upwards [ht hLocal] with y hy
    exact hy (hSorted y)
  have hFull : R = Set.univ := IsClopen.eq_univ ⟨hRClosed, hROpen⟩ ⟨x₀, h₀⟩
  intro x
  have hx : x ∈ R := hFull ▸ Set.mem_univ x
  exact hx

end QtSelection.LR.Horn
