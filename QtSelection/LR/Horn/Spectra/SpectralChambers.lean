import QtSelection.LR.Horn.Spectra.SpectralWalls

/-!
# Constancy of Hermitian realization away from partial-trace walls

The spectrum image is closed, and the common-commutant criterion gives local
openness away from resonance. The ordered fixed-input trace slice is therefore
partitioned into chambers of constant realizability.
-/

noncomputable section

open scoped Topology
open Filter

namespace QtSelection.LR.Horn

variable {n : ℕ}

/-- Along a connected family of ordered output spectra avoiding partial-trace
walls, one Hermitian realization implies realizability of the entire family. -/
theorem hermitianSpectra_of_connected_family {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {α β : Fin n → ℝ} {γ : X → Fin n → ℝ}
    (hContinuity : Continuous γ) (hTrace : ∀ x, TraceCondition α β (γ x))
    (hSorted : ∀ x, Antitone (γ x))
    (hNo : ∀ x, ¬ HasAdditivePartialTraces α β (γ x))
    {x₀ : X} (h₀ : HermitianSpectra α β (γ x₀)) :
    ∀ x, HermitianSpectra α β (γ x) := by
  let R : Set X := {x | HermitianSpectra α β (γ x)}
  have hRClosed : IsClosed R :=
    (isClosed_hermitianSpectra n).preimage
      (continuous_const.prodMk (continuous_const.prodMk hContinuity))
  have hROpen : IsOpen R := isOpen_iff_mem_nhds.mpr fun x hReal ↦ by
    have ht : Tendsto γ (𝓝 x) (𝓝[{s | TraceCondition α β s}] (γ x)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ hContinuity.continuousAt
        (Filter.Eventually.of_forall hTrace)
    have hv := ht ((show HermitianSpectra α β (γ x) from hReal).eventually_of_no_additive_partial_traces
      (hNo x))
    filter_upwards [hv] with y hy
    exact hy (hSorted y)
  have hFull : R = Set.univ := IsClopen.eq_univ ⟨hRClosed, hROpen⟩ ⟨x₀, h₀⟩
  intro x
  have hx : x ∈ R := hFull ▸ Set.mem_univ x
  exact hx

end QtSelection.LR.Horn
