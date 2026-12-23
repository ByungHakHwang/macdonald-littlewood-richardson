import QtSelection.LR.Horn.Spectra.TwoBlockChambers

/-!
# Filling a positive PSD neighborhood across one partial-trace wall
-/

noncomputable section

open scoped Topology
open Filter

namespace QtSelection.LR.Horn

variable {r₁ r₂ : ℕ}

/-- In a convex part of the ordered trace slice meeting just one partial-trace
wall, realizations on both strict sides imply realization throughout. -/
theorem twoBlockSpectra_of_convex_single_wall {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ}
    {C : Set (Fin (r₁+r₂) → ℝ)} (hC : Convex ℝ C)
    (hTrace : ∀ s ∈ C, TraceCondition α β s)
    (hSorted : ∀ s ∈ C, Antitone s)
    (hPos : ∀ s ∈ C, ∀ i, 0 < s i)
    (k : (Fin (r₁+r₂) → ℝ) →ₗ[ℝ] ℝ) (t : ℝ)
    (hWall : ∀ s ∈ C, HasTwoBlockAdditivePartialTraces α β s → k s = t)
    (hAbove : ∃ s ∈ C, t < k s ∧ TwoBlockSpectra α β s)
    (hBelow : ∃ s ∈ C, k s < t ∧ TwoBlockSpectra α β s) :
    ∀ s ∈ C, TwoBlockSpectra α β s := by
  obtain ⟨u, hu, huK, huReal⟩ := hAbove
  obtain ⟨v, hv, hvK, hvReal⟩ := hBelow
  let P := C ∩ k ⁻¹' Set.Ioi t
  let Q := C ∩ k ⁻¹' Set.Iio t
  have hP : Convex ℝ P := hC.inter ((convex_Ioi t).linear_preimage k)
  have hQ : Convex ℝ Q := hC.inter ((convex_Iio t).linear_preimage k)
  let _ : PreconnectedSpace P := isPreconnected_iff_preconnectedSpace.mp hP.isPreconnected
  let _ : PreconnectedSpace Q := isPreconnected_iff_preconnectedSpace.mp hQ.isPreconnected
  have hpReal (s : P) : TwoBlockSpectra α β s.val :=
    twoBlockSpectra_of_connected_family continuous_subtype_val
      (fun x : P ↦ hTrace _ x.property.1) (fun x : P ↦ hSorted _ x.property.1)
      (fun x : P ↦ hPos _ x.property.1)
      (fun x : P ↦ fun hh ↦ by
        have hk : t < k x.val := x.property.2
        rw [hWall _ x.property.1 hh] at hk
        exact lt_irrefl _ hk)
      (x₀ := ⟨u, hu, huK⟩) huReal s
  have hqReal (s : Q) : TwoBlockSpectra α β s.val :=
    twoBlockSpectra_of_connected_family continuous_subtype_val
      (fun x : Q ↦ hTrace _ x.property.1) (fun x : Q ↦ hSorted _ x.property.1)
      (fun x : Q ↦ hPos _ x.property.1)
      (fun x : Q ↦ fun hh ↦ by
        have hk : k x.val < t := x.property.2
        rw [hWall _ x.property.1 hh] at hk
        exact lt_irrefl _ hk)
      (x₀ := ⟨v, hv, hvK⟩) hvReal s
  intro s hs
  rcases lt_trichotomy (k s) t with hlo | he | hhi
  · exact hqReal ⟨s, hs, hlo⟩
  · let f (r : ℝ) := (1 - r) • s + r • u
    have hF : Continuous f :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hF₀ : f 0 = s := by simp [f]
    have hc : IsClosed {w | TwoBlockSpectra α β w} :=
      (isClosed_twoBlockSpectra r₁ r₂).preimage (continuous_const.prodMk
        (continuous_const.prodMk continuous_id))
    have htend : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 s) := by
      rw [← hF₀]
      exact hF.continuousAt.continuousWithinAt
    apply hc.mem_of_tendsto htend
    have hb : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
      (show ∀ᶠ r : ℝ in 𝓝 0, r < 1 from Iio_mem_nhds zero_lt_one).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hb] with r hr hlt
    have hr₀ : 0 < r := hr
    have hfMem : f r ∈ C := hC hs hu (sub_nonneg.mpr hlt.le) hr₀.le (by ring)
    have hfGt : t < k (f r) := by
      change t < k ((1-r) • s + r • u)
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, he]
      nlinarith [mul_pos hr₀ (sub_pos.mpr huK)]
    exact hpReal ⟨f r, hfMem, hfGt⟩
  · exact hpReal ⟨s, hs, hhi⟩

end QtSelection.LR.Horn
