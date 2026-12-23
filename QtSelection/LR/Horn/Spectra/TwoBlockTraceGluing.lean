import QtSelection.LR.Horn.Spectra.TwoBlockSingleWall
import QtSelection.LR.Horn.Spectra.TwoBlockTraceWalls

/-!
# Gluing two-block realizations across partial-trace walls

Away from intersections of distinct wall directions, crossings of the active
wall give open neighborhoods of realized spectra in the fixed-trace chart.
A realized seed then propagates through the connected deletion of these
intersections from an open convex domain.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace QtSelection.LR.Horn

variable {p q : ℕ}
variable {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}

theorem hornTraceChart_tendsto_within_twoBlockTrace {t : ℝ}
    (ht : (∑ i, α i) + ∑ j, β j = t) (z : HornTraceCoordinate (p + q)) :
    Tendsto (hornTraceChart t) (𝓝 z)
      (𝓝[{s | TraceCondition α β s}] (hornTraceChart t z)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (continuous_hornTraceChart t).continuousAt
    (Eventually.of_forall fun x ↦ ht.trans (hornTraceChart_trace t x).symm)

namespace TwoBlockTraceWall

/-- Both sides of the wall admit realized spectra arbitrarily close to the
given chart point. -/
def CrossesLocally (w : TwoBlockTraceWall p q) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (t : ℝ) (z : HornTraceCoordinate (p + q)) : Prop :=
  ∀ U ∈ 𝓝 z,
    (∃ x ∈ U, w.constant α β < hornPartialTrace w.direction.val (hornTraceChart t x) ∧
      TwoBlockSpectra α β (hornTraceChart t x)) ∧
    (∃ x ∈ U, hornPartialTrace w.direction.val (hornTraceChart t x) < w.constant α β ∧
      TwoBlockSpectra α β (hornTraceChart t x))

/-- A crossing expressed in output-slot sums gives a crossing of the
normalized wall. Complementation interchanges the two strict sides. -/
theorem crossesLocally_of_spectrum_nhds {t c : ℝ} {z : HornTraceCoordinate (p + q)}
    {w : TwoBlockTraceWall p q} {K : Finset (Fin (p + q + 1))}
    (ht : (∑ i, α i) + ∑ j, β j = t)
    (hw : w.Active α β (hornTraceChart t z))
    (hSlots : w.direction.val = K ∨ w.direction.val = Kᶜ)
    (hc : (∑ k ∈ K, hornTraceChart t z k) = c)
    (hCross : ∀ U ∈ 𝓝 (hornTraceChart t z),
      (∃ g ∈ U, c < (∑ k ∈ K, g k) ∧ TwoBlockSpectra α β g) ∧
      (∃ g ∈ U, (∑ k ∈ K, g k) < c ∧ TwoBlockSpectra α β g)) :
    w.CrossesLocally α β t z := by
  intro U hU
  have hProj : Tendsto hornTraceProjection (𝓝 (hornTraceChart t z)) (𝓝 z) := by
    simpa only [hornTraceProjection_chart] using
      (continuous_hornTraceProjection.continuousAt (x := hornTraceChart t z)).tendsto
  obtain ⟨⟨u, huU, hu, huReal⟩, ⟨v, hvU, hv, hvReal⟩⟩ :=
    hCross (hornTraceProjection ⁻¹' U) (hProj hU)
  have hChart (g : Fin (p + q + 1) → ℝ) (hg : TwoBlockSpectra α β g) :
      hornTraceChart t (hornTraceProjection g) = g :=
    hornTraceChart_projection ((twoBlockSpectra_trace hg).symm.trans ht)
  have hUChart := hChart u huReal
  have hVChart := hChart v hvReal
  have hUReal : TwoBlockSpectra α β (hornTraceChart t (hornTraceProjection u)) := by
    rwa [hUChart]
  have hVReal : TwoBlockSpectra α β (hornTraceChart t (hornTraceProjection v)) := by
    rwa [hVChart]
  change (∑ k ∈ w.direction.val, hornTraceChart t z k) = w.constant α β at hw
  rcases hSlots with hSlots | hSlots
  · rw [hSlots, hc] at hw
    refine ⟨⟨hornTraceProjection u, huU, ?_, hUReal⟩,
      ⟨hornTraceProjection v, hvU, ?_, hVReal⟩⟩
    · change w.constant α β < ∑ k ∈ w.direction.val, hornTraceChart t (hornTraceProjection u) k
      rwa [hUChart, hSlots, ← hw]
    · change (∑ k ∈ w.direction.val, hornTraceChart t (hornTraceProjection v) k) < w.constant α β
      rwa [hVChart, hSlots, ← hw]
  · rw [hSlots] at hw
    have hCenter := Finset.sum_compl_add_sum K (hornTraceChart t z)
    rw [hw, hc, hornTraceChart_trace] at hCenter
    have hCompU := Finset.sum_compl_add_sum K u
    have hCompV := Finset.sum_compl_add_sum K v
    have htU : (∑ i : Fin (p + q + 1), u i) = t := (twoBlockSpectra_trace huReal).symm.trans ht
    have htV : (∑ i : Fin (p + q + 1), v i) = t := (twoBlockSpectra_trace hvReal).symm.trans ht
    refine ⟨⟨hornTraceProjection v, hvU, ?_, hVReal⟩,
      ⟨hornTraceProjection u, huU, ?_, hUReal⟩⟩
    · change w.constant α β < ∑ k ∈ w.direction.val, hornTraceChart t (hornTraceProjection v) k
      rw [hVChart, hSlots]
      linarith only [hv, hCenter, hCompV, htV]
    · change (∑ k ∈ w.direction.val, hornTraceChart t (hornTraceProjection u) k) < w.constant α β
      rw [hUChart, hSlots]
      linarith only [hu, hCenter, hCompU, htU]

end TwoBlockTraceWall

/-- A local crossing of an isolated active wall fills a neighborhood of
ordered positive lists in the fixed-trace chart. -/
theorem eventually_twoBlockSpectra_of_traceWall_crossing {t : ℝ}
    (ht : (∑ i, α i) + ∑ j, β j = t) {z : HornTraceCoordinate (p + q)}
    (hNear : ∀ᶠ x in 𝓝 z, Antitone (hornTraceChart t x) ∧ ∀ k, 0 < hornTraceChart t x k)
    (hz : z ∉ twoBlockTraceWallIntersections α β t)
    {w : TwoBlockTraceWall p q} (hw : w.Active α β (hornTraceChart t z))
    (hCross : w.CrossesLocally α β t z) :
    ∀ᶠ x in 𝓝 z, TwoBlockSpectra α β (hornTraceChart t x) := by
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp
    (hNear.and (eventually_no_partial_traces_off_twoBlockTraceWall ht hz hw))
  let B := Metric.ball z r
  let C := hornTraceChart t '' B
  have hTraceC : ∀ s ∈ C, TraceCondition α β s := by
    rintro _ ⟨x, _, rfl⟩
    exact ht.trans (hornTraceChart_trace t x).symm
  have hSortC : ∀ s ∈ C, Antitone s := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hBall hx).1.1
  have hPosC : ∀ s ∈ C, ∀ i, 0 < s i := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hBall hx).1.2
  have hWallC : ∀ s ∈ C, HasTwoBlockAdditivePartialTraces α β s →
      hornPartialTrace w.direction.val s = w.constant α β := by
    rintro _ ⟨x, hx, rfl⟩ hAdd
    by_contra hn
    exact (hBall hx).2 hn hAdd
  obtain ⟨⟨u, hu, huAbove, huReal⟩, ⟨v, hv, hvBelow, hvReal⟩⟩ :=
    hCross B (Metric.ball_mem_nhds z hr)
  have hAll := twoBlockSpectra_of_convex_single_wall (α := α) (β := β) (C := C)
    ((convex_ball z r).hornTraceChart_image t) hTraceC hSortC hPosC
    (hornPartialTrace w.direction.val) (w.constant α β) hWallC
    ⟨hornTraceChart t u, ⟨u, hu, rfl⟩, huAbove, huReal⟩
    ⟨hornTraceChart t v, ⟨v, hv, rfl⟩, hvBelow, hvReal⟩
  filter_upwards [Metric.ball_mem_nhds z hr] with x hx
  exact hAll _ ⟨x, hx, rfl⟩

/-- A seed and two-sided crossings at nonlocal realizations off the deleted
wall intersections imply realization on the entire open convex domain. -/
theorem twoBlockSpectra_of_open_convex_traceDomain {t : ℝ}
    (ht : (∑ i, α i) + ∑ j, β j = t) {D : Set (HornTraceCoordinate (p + q))}
    (hOpen : IsOpen D) (hConv : Convex ℝ D)
    (hDomain : ∀ z ∈ D, Antitone (hornTraceChart t z) ∧ ∀ k, 0 < hornTraceChart t z k)
    (hSeed : ∃ z ∈ D \ twoBlockTraceWallIntersections α β t,
      TwoBlockSpectra α β (hornTraceChart t z))
    (hCross : ∀ z ∈ D \ twoBlockTraceWallIntersections α β t,
      TwoBlockSpectra α β (hornTraceChart t z) →
      (¬ ∀ᶠ s in 𝓝[{s | TraceCondition α β s}] (hornTraceChart t z),
        Antitone s → TwoBlockSpectra α β s) →
      ∃ w : TwoBlockTraceWall p q, w.Active α β (hornTraceChart t z) ∧ w.CrossesLocally α β t z) :
    ∀ z ∈ D, TwoBlockSpectra α β (hornTraceChart t z) := by
  let X := D \ twoBlockTraceWallIntersections α β t
  obtain ⟨z₀, hz₀, hReal₀⟩ := hSeed
  have hX := isPathConnected_diff_twoBlockTraceWallIntersections α β t hOpen hConv ⟨z₀, hz₀.1⟩
  let _ : ConnectedSpace X := isConnected_iff_connectedSpace.mp hX.isConnected
  let R : Set (HornTraceCoordinate (p + q)) := {z | TwoBlockSpectra α β (hornTraceChart t z)}
  have hRClosed : IsClosed R := (isClosed_twoBlockSpectra p (q + 1)).preimage
    (continuous_const.prodMk (continuous_const.prodMk (continuous_hornTraceChart t)))
  let S : Set X := Subtype.val ⁻¹' R
  have hClosed : IsClosed S := hRClosed.preimage continuous_subtype_val
  have hIsLocal (z : X) (hz : z ∈ S) : R ∈ 𝓝 z.val := by
    have hNear : ∀ᶠ x in 𝓝 z.val, Antitone (hornTraceChart t x) ∧ ∀ k, 0 < hornTraceChart t x k :=
      Filter.Eventually.mono (hOpen.mem_nhds z.property.1) hDomain
    by_cases hLocal : ∀ᶠ s in 𝓝[{s | TraceCondition α β s}] (hornTraceChart t z.val),
        Antitone s → TwoBlockSpectra α β s
    · filter_upwards [hornTraceChart_tendsto_within_twoBlockTrace ht z.val hLocal, hNear] with x hx hOrd
      exact hx hOrd.1
    · obtain ⟨w, hw, hCross'⟩ := hCross z.val z.property hz hLocal
      exact eventually_twoBlockSpectra_of_traceWall_crossing ht hNear z.property.2 hw hCross'
  have hOpen' : IsOpen S := isOpen_iff_mem_nhds.mpr fun z hz ↦
    continuous_subtype_val.continuousAt (x := z) (hIsLocal z hz)
  have hFull : S = univ := IsClopen.eq_univ ⟨hClosed, hOpen'⟩ ⟨⟨z₀, hz₀⟩, hReal₀⟩
  have hXReal : X ⊆ R := fun x hx ↦ show (⟨x, hx⟩ : X) ∈ S from hFull ▸ mem_univ _
  intro z hz
  exact closure_minimal hXReal hRClosed (subset_closure_diff_twoBlockTraceWallIntersections α β t hOpen hz)

end QtSelection.LR.Horn
