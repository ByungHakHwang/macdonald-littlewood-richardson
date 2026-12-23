import QtSelection.LR.Horn.Spectra.SpectralChambers
import QtSelection.LR.Horn.Spectra.HermitianTraceWalls

/-!
# Gluing Hermitian realizations across partial-trace walls

Away from intersections of distinct wall directions, crossings of the active
wall give open neighborhoods of realized spectra in the fixed-trace chart.
A realized seed then propagates through the connected deletion of these
intersections from an open convex domain.
-/

noncomputable section

open Filter Set
open scoped Topology Convex

namespace QtSelection.LR.Horn

variable {n : ℕ}
variable {α : Fin (n + 1) → ℝ} {β : Fin (n + 1) → ℝ}

theorem hornTraceChart_tendsto_within_hermitianTrace {t : ℝ}
    (ht : (∑ i, α i) + ∑ j, β j = t) (z : HornTraceCoordinate n) :
    Tendsto (hornTraceChart t) (𝓝 z)
      (𝓝[{s | TraceCondition α β s}] (hornTraceChart t z)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (continuous_hornTraceChart t).continuousAt
    (Eventually.of_forall fun x ↦ ht.trans (hornTraceChart_trace t x).symm)

namespace HermitianTraceWall

/-- Both sides of the wall admit realized spectra arbitrarily close to the
given chart point. -/
def CrossesLocally (w : HermitianTraceWall n) (α : Fin (n + 1) → ℝ) (β : Fin (n + 1) → ℝ)
    (t : ℝ) (z : HornTraceCoordinate n) : Prop :=
  ∀ U ∈ 𝓝 z,
    (∃ x ∈ U, w.constant α β < hornPartialTrace w.direction.val (hornTraceChart t x) ∧
      HermitianSpectra α β (hornTraceChart t x)) ∧
    (∃ x ∈ U, hornPartialTrace w.direction.val (hornTraceChart t x) < w.constant α β ∧
      HermitianSpectra α β (hornTraceChart t x))

/-- A crossing expressed in output-slot sums gives a crossing of the
normalized wall. Complementation interchanges the two strict sides. -/
theorem crossesLocally_of_spectrum_nhds {t c : ℝ} {z : HornTraceCoordinate n}
    {w : HermitianTraceWall n} {K : Finset (Fin (n + 1))}
    (ht : (∑ i, α i) + ∑ j, β j = t)
    (hw : w.Active α β (hornTraceChart t z))
    (hSlots : w.direction.val = K ∨ w.direction.val = Kᶜ)
    (hc : (∑ k ∈ K, hornTraceChart t z k) = c)
    (hCross : ∀ U ∈ 𝓝 (hornTraceChart t z),
      (∃ g ∈ U, c < (∑ k ∈ K, g k) ∧ HermitianSpectra α β g) ∧
      (∃ g ∈ U, (∑ k ∈ K, g k) < c ∧ HermitianSpectra α β g)) :
    w.CrossesLocally α β t z := by
  intro U hU
  have hProj : Tendsto hornTraceProjection (𝓝 (hornTraceChart t z)) (𝓝 z) := by
    simpa only [hornTraceProjection_chart] using
      (continuous_hornTraceProjection.continuousAt (x := hornTraceChart t z)).tendsto
  obtain ⟨⟨u, huU, hu, huReal⟩, ⟨v, hvU, hv, hvReal⟩⟩ :=
    hCross (hornTraceProjection ⁻¹' U) (hProj hU)
  have hChart (g : Fin (n + 1) → ℝ) (hg : HermitianSpectra α β g) :
      hornTraceChart t (hornTraceProjection g) = g :=
    hornTraceChart_projection ((hermitianSpectra_trace hg).symm.trans ht)
  have hUChart := hChart u huReal
  have hVChart := hChart v hvReal
  have hUReal : HermitianSpectra α β (hornTraceChart t (hornTraceProjection u)) := by
    rwa [hUChart]
  have hVReal : HermitianSpectra α β (hornTraceChart t (hornTraceProjection v)) := by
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
    have htU : (∑ i : Fin (n + 1), u i) = t := (hermitianSpectra_trace huReal).symm.trans ht
    have htV : (∑ i : Fin (n + 1), v i) = t := (hermitianSpectra_trace hvReal).symm.trans ht
    refine ⟨⟨hornTraceProjection v, hvU, ?_, hVReal⟩,
      ⟨hornTraceProjection u, huU, ?_, hUReal⟩⟩
    · change w.constant α β < ∑ k ∈ w.direction.val, hornTraceChart t (hornTraceProjection v) k
      rw [hVChart, hSlots]
      linarith only [hv, hCenter, hCompV, htV]
    · change (∑ k ∈ w.direction.val, hornTraceChart t (hornTraceProjection u) k) < w.constant α β
      rw [hUChart, hSlots]
      linarith only [hu, hCenter, hCompU, htU]

end HermitianTraceWall


/-- The ordered trace slice across one partial-trace wall is realized when
there is a realization on each of its strict sides. -/
theorem hermitianSpectra_of_convex_single_linear_wall
    {C : Set (Fin (n + 1) → ℝ)} (hC : Convex ℝ C)
    (hTrace : ∀ s ∈ C, TraceCondition α β s)
    (hSorted : ∀ s ∈ C, Antitone s)
    (k : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) (t : ℝ)
    (hWall : ∀ s ∈ C, HasAdditivePartialTraces α β s → k s = t)
    (hAbove : ∃ s ∈ C, t < k s ∧ HermitianSpectra α β s)
    (hBelow : ∃ s ∈ C, k s < t ∧ HermitianSpectra α β s) :
    ∀ s ∈ C, HermitianSpectra α β s := by
  obtain ⟨u, hu, huK, huReal⟩ := hAbove
  obtain ⟨v, hv, hvK, hvReal⟩ := hBelow
  let P := C ∩ k ⁻¹' Ioi t
  let Q := C ∩ k ⁻¹' Iio t
  have hP : Convex ℝ P := hC.inter ((convex_Ioi t).linear_preimage k)
  have hQ : Convex ℝ Q := hC.inter ((convex_Iio t).linear_preimage k)
  let _ : PreconnectedSpace P := isPreconnected_iff_preconnectedSpace.mp hP.isPreconnected
  let _ : PreconnectedSpace Q := isPreconnected_iff_preconnectedSpace.mp hQ.isPreconnected
  have hpReal (s : P) : HermitianSpectra α β s.val :=
    hermitianSpectra_of_connected_family continuous_subtype_val
      (fun x : P ↦ hTrace _ x.property.1) (fun x : P ↦ hSorted _ x.property.1)
      (fun x : P ↦ fun hh ↦ (not_lt_of_ge (hWall _ x.property.1 hh).le) x.property.2)
      (x₀ := ⟨u, hu, huK⟩) huReal s
  have hqReal (s : Q) : HermitianSpectra α β s.val :=
    hermitianSpectra_of_connected_family continuous_subtype_val
      (fun x : Q ↦ hTrace _ x.property.1) (fun x : Q ↦ hSorted _ x.property.1)
      (fun x : Q ↦ fun hh ↦ (not_lt_of_ge (hWall _ x.property.1 hh).ge) x.property.2)
      (x₀ := ⟨v, hv, hvK⟩) hvReal s
  intro s hs
  rcases lt_trichotomy (k s) t with hlo | he | hhi
  · exact hqReal ⟨s, hs, hlo⟩
  · let R := {w | HermitianSpectra α β w}
    have hClosed : IsClosed R := (isClosed_hermitianSpectra (n + 1)).preimage
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hSeg : openSegment ℝ s u ⊆ R := by
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      have hMem := hC hs hu ha.le hb.le hab
      have hGt : t < k (a • s + b • u) := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, he]
        calc
          t = a * t + b * t := by rw [← add_mul, hab, one_mul]
          _ < a * t + b * k u := add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left huK hb)
      exact hpReal ⟨a • s + b • u, hMem, hGt⟩
    exact closure_minimal hSeg hClosed (segment_subset_closure_openSegment (left_mem_segment ℝ s u))
  · exact hpReal ⟨s, hs, hhi⟩

/-- A local crossing of an isolated active wall fills a neighborhood of
ordered lists in the fixed-trace chart. -/
theorem eventually_hermitianSpectra_of_traceWall_crossing {t : ℝ}
    (ht : (∑ i, α i) + ∑ j, β j = t) {z : HornTraceCoordinate n}
    (hNear : ∀ᶠ x in 𝓝 z, Antitone (hornTraceChart t x))
    (hz : z ∉ hermitianTraceWallIntersections α β t)
    {w : HermitianTraceWall n} (hw : w.Active α β (hornTraceChart t z))
    (hCross : w.CrossesLocally α β t z) :
    ∀ᶠ x in 𝓝 z, HermitianSpectra α β (hornTraceChart t x) := by
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp
    (hNear.and (eventually_no_partial_traces_off_hermitianTraceWall ht hz hw))
  let B := Metric.ball z r
  let C := hornTraceChart t '' B
  have hTraceC : ∀ s ∈ C, TraceCondition α β s := by
    rintro _ ⟨x, _, rfl⟩
    exact ht.trans (hornTraceChart_trace t x).symm
  have hSortC : ∀ s ∈ C, Antitone s := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hBall hx).1
  have hWallC : ∀ s ∈ C, HasAdditivePartialTraces α β s →
      hornPartialTrace w.direction.val s = w.constant α β := by
    rintro _ ⟨x, hx, rfl⟩ hAdd
    by_contra hn
    exact (hBall hx).2 hn hAdd
  obtain ⟨⟨u, hu, huAbove, huReal⟩, ⟨v, hv, hvBelow, hvReal⟩⟩ :=
    hCross B (Metric.ball_mem_nhds z hr)
  have hAll := hermitianSpectra_of_convex_single_linear_wall (α := α) (β := β) (C := C)
    ((convex_ball z r).hornTraceChart_image t) hTraceC hSortC
    (hornPartialTrace w.direction.val) (w.constant α β) hWallC
    ⟨hornTraceChart t u, ⟨u, hu, rfl⟩, huAbove, huReal⟩
    ⟨hornTraceChart t v, ⟨v, hv, rfl⟩, hvBelow, hvReal⟩
  filter_upwards [Metric.ball_mem_nhds z hr] with x hx
  exact hAll _ ⟨x, hx, rfl⟩

/-- A seed and two-sided crossings at nonlocal realizations off the deleted
wall intersections imply realization on the entire open convex domain. -/
theorem hermitianSpectra_of_open_convex_traceDomain {t : ℝ}
    (ht : (∑ i, α i) + ∑ j, β j = t) {D : Set (HornTraceCoordinate n)}
    (hOpen : IsOpen D) (hConv : Convex ℝ D)
    (hDomain : ∀ z ∈ D, Antitone (hornTraceChart t z))
    (hSeed : ∃ z ∈ D \ hermitianTraceWallIntersections α β t,
      HermitianSpectra α β (hornTraceChart t z))
    (hCross : ∀ z ∈ D \ hermitianTraceWallIntersections α β t,
      HermitianSpectra α β (hornTraceChart t z) →
      (¬ ∀ᶠ s in 𝓝[{s | TraceCondition α β s}] (hornTraceChart t z),
        Antitone s → HermitianSpectra α β s) →
      ∃ w : HermitianTraceWall n, w.Active α β (hornTraceChart t z) ∧ w.CrossesLocally α β t z) :
    ∀ z ∈ D, HermitianSpectra α β (hornTraceChart t z) := by
  let X := D \ hermitianTraceWallIntersections α β t
  obtain ⟨z₀, hz₀, hReal₀⟩ := hSeed
  have hX := isPathConnected_diff_hermitianTraceWallIntersections α β t hOpen hConv ⟨z₀, hz₀.1⟩
  let _ : ConnectedSpace X := isConnected_iff_connectedSpace.mp hX.isConnected
  let R : Set (HornTraceCoordinate n) := {z | HermitianSpectra α β (hornTraceChart t z)}
  have hRClosed : IsClosed R := (isClosed_hermitianSpectra (n + 1)).preimage
    (continuous_const.prodMk (continuous_const.prodMk (continuous_hornTraceChart t)))
  let S : Set X := Subtype.val ⁻¹' R
  have hClosed : IsClosed S := hRClosed.preimage continuous_subtype_val
  have hIsLocal (z : X) (hz : z ∈ S) : R ∈ 𝓝 z.val := by
    have hNear : ∀ᶠ x in 𝓝 z.val, Antitone (hornTraceChart t x) :=
      Filter.Eventually.mono (hOpen.mem_nhds z.property.1) hDomain
    by_cases hLocal : ∀ᶠ s in 𝓝[{s | TraceCondition α β s}] (hornTraceChart t z.val),
        Antitone s → HermitianSpectra α β s
    · filter_upwards [hornTraceChart_tendsto_within_hermitianTrace ht z.val hLocal, hNear] with x hx hOrd
      exact hx hOrd
    · obtain ⟨w, hw, hCross'⟩ := hCross z.val z.property hz hLocal
      exact eventually_hermitianSpectra_of_traceWall_crossing ht hNear z.property.2 hw hCross'
  have hOpen' : IsOpen S := isOpen_iff_mem_nhds.mpr fun z hz ↦
    continuous_subtype_val.continuousAt (x := z) (hIsLocal z hz)
  have hFull : S = univ := IsClopen.eq_univ ⟨hClosed, hOpen'⟩ ⟨⟨z₀, hz₀⟩, hReal₀⟩
  have hXReal : X ⊆ R := fun x hx ↦ show (⟨x, hx⟩ : X) ∈ S from hFull ▸ mem_univ _
  intro z hz
  exact closure_minimal hXReal hRClosed (subset_closure_diff_hermitianTraceWallIntersections α β t hOpen hz)

end QtSelection.LR.Horn
