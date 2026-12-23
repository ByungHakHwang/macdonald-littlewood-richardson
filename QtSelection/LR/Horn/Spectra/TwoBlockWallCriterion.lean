import QtSelection.LR.Horn.Spectra.TwoBlockStrictDomain

/-!
# Reduction of the two-block criterion to local crossings

A seed in the strict Horn domain and a crossing at each isolated nonlocal
realization yield every strict realization. Mixing an arbitrary weak triple
with a strict seed handles repeated and zero spectral entries by closedness.
-/

noncomputable section

open Filter Set
open scoped ComplexOrder Convex Topology

namespace QtSelection.LR.Horn

/-- At a realized nonlocal point in the strict Horn domain, away from
intersections of distinct wall directions, there is a two-sided crossing. -/
def TwoBlockStrictWallCrossings (p q : ℕ) : Prop :=
  ∀ {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ},
    StrictAnti α → StrictAnti β → (∀ i, 0 < α i) → (∀ j, 0 < β j) →
    let t := (∑ i, α i) + ∑ j, β j
    ∀ z ∈ twoBlockStrictDomain α β t \ twoBlockTraceWallIntersections α β t,
      TwoBlockSpectra α β (hornTraceChart t z) →
      (¬ ∀ᶠ s in 𝓝[{s | TraceCondition α β s}] (hornTraceChart t z),
        Antitone s → TwoBlockSpectra α β s) →
      ∃ w : TwoBlockTraceWall p q, w.Active α β (hornTraceChart t z) ∧ w.CrossesLocally α β t z

variable {p q : ℕ}

/-- Weak necessity and the strict local crossing condition yield
realizations on the strict Horn domain. -/
theorem twoBlockSpectra_of_strictOutput_of_wallCrossings (hp : 0 < p)
    (hCross : TwoBlockStrictWallCrossings p q)
    {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ} {γ : Fin (p + q + 1) → ℝ}
    (hα : StrictAnti α) (hβ : StrictAnti β) (hα₀ : ∀ i, 0 < α i) (hβ₀ : ∀ j, 0 < β j)
    (hTests : ∀ g, TwoBlockSpectra α β g → TwoBlockInequalities α β g)
    (hTrace : TraceCondition α β γ) (hγ : StrictTwoBlockOutput α β γ) :
    TwoBlockSpectra α β γ := by
  let t := (∑ i, α i) + ∑ j, β j
  let z := hornTraceProjection γ
  have hChart : hornTraceChart t z = γ := hornTraceChart_projection hTrace.symm
  have hz : z ∈ twoBlockStrictDomain α β t := by
    change StrictTwoBlockOutput α β (hornTraceChart t z)
    rwa [hChart]
  obtain ⟨z₀, hz₀, hOff, hReal⟩ := exists_realized_twoBlockStrictDomain_off_walls hp hα hβ hα₀ hβ₀ hTests
  have hSeed : ∃ x ∈ twoBlockStrictDomain α β t \ twoBlockTraceWallIntersections α β t,
      TwoBlockSpectra α β (hornTraceChart t x) :=
    ⟨z₀, ⟨hz₀, fun h ↦ hOff (twoBlockTraceWallIntersections_subset_walls α β t h)⟩, hReal⟩
  have hAll := twoBlockSpectra_of_open_convex_traceDomain (α := α) (β := β) (t := t) rfl
    (isOpen_twoBlockStrictDomain α β t) (convex_twoBlockStrictDomain α β t)
    (fun x hx ↦ ⟨hx.1.antitone, hx.2.1⟩) hSeed (hCross hα hβ hα₀ hβ₀)
  simpa only [hChart] using hAll z hz

/-- The weak two-block criterion for two positive block lengths follows
from necessity and the strict local crossing condition. -/
theorem twoBlockSpectra_iff_trace_and_inequalities_of_wallCrossings (hp : 0 < p)
    (hNec : ∀ (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) (γ : Fin (p + q + 1) → ℝ),
      TwoBlockSpectra α β γ → TwoBlockInequalities α β γ)
    (hCross : TwoBlockStrictWallCrossings p q)
    {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ} {γ : Fin (p + q + 1) → ℝ}
    (hα : Antitone α) (hβ : Antitone β) (hγ : Antitone γ)
    (hα₀ : ∀ i, 0 ≤ α i) (hβ₀ : ∀ j, 0 ≤ β j) (hγ₀ : ∀ k, 0 ≤ γ k) :
    TwoBlockSpectra α β γ ↔ TraceCondition α β γ ∧ TwoBlockInequalities α β γ := by
  constructor
  · intro h
    exact ⟨twoBlockSpectra_trace h, hNec α β γ h⟩
  rintro ⟨hTrace, hTests⟩
  let α₀ := descendingPositiveList p
  let β₀ := descendingPositiveList (q + 1)
  let t₀ := (∑ i, α₀ i) + ∑ j, β₀ j
  have hαSeed : StrictAnti α₀ := strictAnti_descendingPositiveList _
  have hβSeed : StrictAnti β₀ := strictAnti_descendingPositiveList _
  have hαSeedPos : ∀ i, 0 < α₀ i := descendingPositiveList_pos
  have hβSeedPos : ∀ j, 0 < β₀ j := descendingPositiveList_pos
  obtain ⟨z₀, hz₀, _, hSeed⟩ :=
    exists_realized_twoBlockStrictDomain_off_walls hp hαSeed hβSeed hαSeedPos hβSeedPos (hNec α₀ β₀)
  let γ₀ := hornTraceChart t₀ z₀
  have hγSeed : StrictTwoBlockOutput α₀ β₀ γ₀ := hz₀
  let T := (Fin p → ℝ) × (Fin (q + 1) → ℝ) × (Fin (p + q + 1) → ℝ)
  let C : Set T := {v | TwoBlockSpectra v.1 v.2.1 v.2.2}
  let P : T := (α, β, γ)
  let Q : T := (α₀, β₀, γ₀)
  have hSeg : openSegment ℝ P Q ⊆ C := by
    rintro _ ⟨a, b, ha, hb, _, rfl⟩
    let α' := a • α + b • α₀
    let β' := a • β + b • β₀
    let γ' := a • γ + b • γ₀
    change TwoBlockSpectra α' β' γ'
    have hTrace' : TraceCondition α' β' γ' := by
      have hSeedTrace := twoBlockSpectra_trace hSeed
      change TraceCondition α₀ β₀ γ₀ at hSeedTrace
      unfold TraceCondition at hSeedTrace hTrace ⊢
      simp only [α', β', γ', sum_weighted_add]
      linear_combination a * hTrace + b * hSeedTrace
    apply twoBlockSpectra_of_strictOutput_of_wallCrossings hp hCross
      (strictAnti_weighted_add hα hαSeed ha.le hb) (strictAnti_weighted_add hβ hβSeed ha.le hb)
      (pos_weighted_add hα₀ hαSeedPos ha.le hb) (pos_weighted_add hβ₀ hβSeedPos ha.le hb)
      (hNec α' β') hTrace'
    refine ⟨strictAnti_weighted_add hγ hγSeed.1 ha.le hb,
      pos_weighted_add hγ₀ hγSeed.2.1 ha.le hb, ?_⟩
    intro I J K hK hLt hCard hLR
    have hh := weighted_add_lt ha.le hb (hTests I J K hCard hLR)
      (hγSeed.2.2 I J K hK hLt hCard hLR)
    change (∑ i ∈ I, α' i) + (∑ j ∈ J, β' j) < ∑ k ∈ K, γ' k
    simp only [α', β', γ', sum_weighted_add]
    simpa only [mul_add, add_assoc, add_left_comm, add_comm] using! hh
  exact closure_minimal hSeg (isClosed_twoBlockSpectra p (q + 1))
    (segment_subset_closure_openSegment (left_mem_segment ℝ P Q))

end QtSelection.LR.Horn
