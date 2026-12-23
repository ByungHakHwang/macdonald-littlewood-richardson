import QtSelection.LR.Horn.Spectra.TwoBlockStrictDomain

/-!
# Upper partial-trace tests for two-block realizations

At a positive simple realization away from the additive walls, every
necessary upper test on a proper nonempty output subset is strict. This
provides a seed for the chamber argument with any fixed family of upper
tests. A segment from this strict seed gives the weak criterion by closedness.
-/

noncomputable section

open Filter Set
open scoped Convex Topology

namespace QtSelection.LR.Horn

/-- Three index sets for an upper inequality on padded input lists. -/
abbrev TraceUpperTest (n : ℕ) := Finset (Fin n) × Finset (Fin n) × Finset (Fin n)

namespace TraceUpperTest

/-- The indices appearing in the output partial trace. -/
def output {n : ℕ} (w : TraceUpperTest n) : Finset (Fin n) := w.2.2

/-- The upper bound obtained by reading the padded input lists. -/
def bound {n r₁ r₂ : ℕ} (w : TraceUpperTest n) (α : Fin r₁ → ℝ) (β : Fin r₂ → ℝ) : ℝ :=
  (∑ i ∈ w.1, padSpectrum α i) + ∑ j ∈ w.2.1, padSpectrum β j

/-- The output indices give a nonconstant partial trace on a fixed-trace slice. -/
def Proper {n : ℕ} (w : TraceUpperTest n) : Prop :=
  w.output.Nonempty ∧ w.output ≠ Finset.univ

end TraceUpperTest

/-- The weak inequalities of a family of upper partial-trace tests. -/
def TraceUpperTests {n r₁ r₂ : ℕ} (tests : Set (TraceUpperTest n))
    (α : Fin r₁ → ℝ) (β : Fin r₂ → ℝ) (γ : Fin n → ℝ) : Prop :=
  ∀ w ∈ tests, (∑ k ∈ w.output, γ k) ≤ w.bound α β

/-- Positive simple output lists strictly satisfying the selected tests. -/
def StrictTraceUpperOutput {n r₁ r₂ : ℕ} (tests : Set (TraceUpperTest n))
    (α : Fin r₁ → ℝ) (β : Fin r₂ → ℝ) (γ : Fin n → ℝ) : Prop :=
  StrictAnti γ ∧ (∀ k, 0 < γ k) ∧ ∀ w ∈ tests, (∑ k ∈ w.output, γ k) < w.bound α β

variable {p q : ℕ}
variable {tests : Set (TraceUpperTest (p + q + 1))}
variable {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
variable {γ : Fin (p + q + 1) → ℝ}

/-- The positive simple output domain of strict upper tests in trace coordinates. -/
def traceUpperStrictDomain (tests : Set (TraceUpperTest (p + q + 1)))
    (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) (t : ℝ) : Set (HornTraceCoordinate (p + q)) :=
  {z | StrictTraceUpperOutput tests α β (hornTraceChart t z)}

theorem isOpen_traceUpperStrictDomain (tests : Set (TraceUpperTest (p + q + 1)))
    (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) (t : ℝ) :
    IsOpen (traceUpperStrictDomain tests α β t) := by
  let W (w : tests) : Set (HornTraceCoordinate (p + q)) :=
    {z | hornPartialTrace w.val.output (hornTraceChart t z) < w.val.bound α β}
  have he : traceUpperStrictDomain tests α β t =
      {z | StrictAnti (hornTraceChart t z)} ∩ {z | ∀ i, 0 < hornTraceChart t z i} ∩ ⋂ w, W w := by
    ext z
    constructor
    · rintro ⟨hs, hp, hTests⟩
      exact ⟨⟨hs, hp⟩, mem_iInter.mpr fun w ↦ hTests w.val w.property⟩
    · rintro ⟨⟨hs, hp⟩, hTests⟩
      exact ⟨hs, hp, fun w hw ↦ mem_iInter.mp hTests ⟨w, hw⟩⟩
  rw [he]
  exact ((isOpen_strictAnti_chart (p + q) t).inter (isOpen_positive_chart (p + q) t)).inter
    (isOpen_iInter_of_finite fun w ↦ isOpen_lt
      ((hornPartialTrace w.val.output).continuous_of_finiteDimensional.comp (continuous_hornTraceChart t))
      continuous_const)

theorem convex_traceUpperStrictDomain (tests : Set (TraceUpperTest (p + q + 1)))
    (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) (t : ℝ) :
    Convex ℝ (traceUpperStrictDomain tests α β t) := by
  intro z hz x hx a b ha hb hab
  obtain ⟨hOz, hPz, hTz⟩ := (show StrictTraceUpperOutput tests α β (hornTraceChart t z) from hz)
  obtain ⟨hOx, hPx, hTx⟩ := (show StrictTraceUpperOutput tests α β (hornTraceChart t x) from hx)
  change StrictTraceUpperOutput tests α β (hornTraceChart t (a • z + b • x))
  rw [hornTraceChart_affine t z x hab]
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    exact affine_lt ha hb hab (hOz hij) (hOx hij)
  · intro i
    change 0 < a * hornTraceChart t z i + b * hornTraceChart t x i
    simpa only [mul_zero, add_zero] using affine_lt ha hb hab (hPz i) (hPx i)
  · intro w hw
    rw [sum_weighted_add]
    have h := affine_lt ha hb hab (hTz w hw) (hTx w hw)
    rwa [← add_mul, hab, one_mul] at h

private theorem eventually_realized_chart_of_off_walls {t : ℝ}
    (ht : (∑ i, α i) + ∑ j, β j = t) {z : HornTraceCoordinate (p + q)}
    (hOff : z ∉ twoBlockTraceWalls α β t) (hReal : TwoBlockSpectra α β (hornTraceChart t z))
    (hOrder : StrictAnti (hornTraceChart t z)) (hPos : ∀ i, 0 < hornTraceChart t z i) :
    ∀ᶠ x in 𝓝 z, TwoBlockSpectra α β (hornTraceChart t x) := by
  have hLocal : ∀ᶠ s in 𝓝[{s | TraceCondition α β s}] (hornTraceChart t z),
      Antitone s → TwoBlockSpectra α β s := by
    by_contra hn
    have hTrace : TraceCondition α β (hornTraceChart t z) := ht.trans (hornTraceChart_trace t z).symm
    obtain ⟨w, hw⟩ := (hasTwoBlockAdditivePartialTraces_iff_exists_active hTrace).mp
      (hReal.hasTwoBlockAdditivePartialTraces_of_boundary hPos hn)
    exact hOff (mem_iUnion.mpr ⟨w, hw⟩)
  have hNear := (isOpen_strictAnti_chart (p + q) t).mem_nhds hOrder
  filter_upwards [hornTraceChart_tendsto_within_twoBlockTrace ht z hLocal, hNear] with x hx hOrd
  exact hx (show StrictAnti (hornTraceChart t x) from hOrd).antitone

private theorem lt_partialTrace_bound_of_eventually_le {n : ℕ} {t c : ℝ}
    {z : HornTraceCoordinate n} (K : Finset (Fin (n + 1)))
    (hK : K.Nonempty) (hProper : K ≠ Finset.univ) (hle : ∑ k ∈ K, hornTraceChart t z k ≤ c)
    (hNear : ∀ᶠ x in 𝓝 z, (∑ k ∈ K, hornTraceChart t x k) ≤ c) :
    (∑ k ∈ K, hornTraceChart t z k) < c := by
  refine lt_of_le_of_ne hle fun he ↦ ?_
  obtain ⟨i, hi⟩ := hK
  obtain ⟨j, hj⟩ := (Finset.nonempty_iff_ne_empty.mpr (by simpa using hProper) : Kᶜ.Nonempty)
  let v := hornTraceDelta i j
  have hv : hornWallNormal K v = 1 := by
    rw [hornWallNormal_delta]
    simp [hi, Finset.mem_compl.mp hj]
  let f (s : ℝ) := z + s • v
  have hF : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hF₀ : f 0 = z := by simp [f]
  have hTend : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 z) :=
    hF₀ ▸ hF.continuousAt.continuousWithinAt
  have hSmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, hsLe⟩ := (hSmall.and (hTend hNear)).exists
  change (∑ k ∈ K, hornTraceChart t (z + s • v) k) ≤ c at hsLe
  rw [hornPartialTrace_chart, map_add, map_smul, hv, smul_eq_mul, mul_one] at hsLe
  rw [hornPartialTrace_chart] at he
  linarith only [hs, hsLe, he]

/-- Necessity of proper upper tests makes them strict at a positive simple
realization away from the additive partial-trace walls. -/
theorem strictTraceUpperOutput_of_realization_off_walls {t : ℝ}
    (ht : (∑ i, α i) + ∑ j, β j = t) {z : HornTraceCoordinate (p + q)}
    (hProper : ∀ w ∈ tests, w.Proper)
    (hNec : ∀ g, TwoBlockSpectra α β g → TraceUpperTests tests α β g)
    (hOff : z ∉ twoBlockTraceWalls α β t)
    (hReal : TwoBlockSpectra α β (hornTraceChart t z))
    (hOrder : StrictAnti (hornTraceChart t z)) (hPos : ∀ i, 0 < hornTraceChart t z i) :
    StrictTraceUpperOutput tests α β (hornTraceChart t z) := by
  refine ⟨hOrder, hPos, fun w hw ↦ ?_⟩
  have hN := eventually_realized_chart_of_off_walls ht hOff hReal hOrder hPos
  exact lt_partialTrace_bound_of_eventually_le w.output (hProper w hw).1 (hProper w hw).2
    (hNec _ hReal w hw) (hN.mono fun _ hx ↦ hNec _ hx w hw)

private theorem exists_realized_traceUpperStrictDomain_off_walls
    (hp : 0 < p) (hα : StrictAnti α) (hβ : StrictAnti β)
    (hα₀ : ∀ i, 0 < α i) (hβ₀ : ∀ j, 0 < β j)
    (hProper : ∀ w ∈ tests, w.Proper)
    (hNec : ∀ g, TwoBlockSpectra α β g → TraceUpperTests tests α β g) :
    let t := (∑ i, α i) + ∑ j, β j
    ∃ z ∈ traceUpperStrictDomain tests α β t, z ∉ twoBlockTraceWalls α β t ∧
      TwoBlockSpectra α β (hornTraceChart t z) := by
  obtain ⟨z, hOrder, hPos, hOff, hReal⟩ := exists_realized_twoBlock_output_off_walls hp hα hβ hα₀ hβ₀
  exact ⟨z, strictTraceUpperOutput_of_realization_off_walls rfl hProper hNec hOff hReal hOrder hPos,
    hOff, hReal⟩

/-- At each positive simple strict-domain boundary off the intersections of
distinct additive walls, a realized point admits a two-sided crossing. -/
def TraceUpperWallCrossings (p q : ℕ) (tests : Set (TraceUpperTest (p + q + 1))) : Prop :=
  ∀ {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ},
    StrictAnti α → StrictAnti β → (∀ i, 0 < α i) → (∀ j, 0 < β j) →
    let t := (∑ i, α i) + ∑ j, β j
    ∀ z ∈ traceUpperStrictDomain tests α β t \ twoBlockTraceWallIntersections α β t,
      TwoBlockSpectra α β (hornTraceChart t z) →
      (¬ ∀ᶠ s in 𝓝[{s | TraceCondition α β s}] (hornTraceChart t z),
        Antitone s → TwoBlockSpectra α β s) →
      ∃ w : TwoBlockTraceWall p q, w.Active α β (hornTraceChart t z) ∧ w.CrossesLocally α β t z

/-- Necessary upper tests and local crossing give every realization in the
strict upper-test domain. -/
theorem twoBlockSpectra_of_strictUpperOutput_of_wallCrossings (hp : 0 < p)
    (hProper : ∀ w ∈ tests, w.Proper) (hCross : TraceUpperWallCrossings p q tests)
    (hα : StrictAnti α) (hβ : StrictAnti β) (hα₀ : ∀ i, 0 < α i) (hβ₀ : ∀ j, 0 < β j)
    (hNec : ∀ g, TwoBlockSpectra α β g → TraceUpperTests tests α β g)
    (hTrace : TraceCondition α β γ) (hγ : StrictTraceUpperOutput tests α β γ) :
    TwoBlockSpectra α β γ := by
  let t := (∑ i, α i) + ∑ j, β j
  let z := hornTraceProjection γ
  have hChart : hornTraceChart t z = γ := hornTraceChart_projection hTrace.symm
  have hz : z ∈ traceUpperStrictDomain tests α β t := by
    change StrictTraceUpperOutput tests α β (hornTraceChart t z)
    rwa [hChart]
  obtain ⟨z₀, hz₀, hOff, hReal⟩ :=
    exists_realized_traceUpperStrictDomain_off_walls hp hα hβ hα₀ hβ₀ hProper hNec
  have hSeed : ∃ x ∈ traceUpperStrictDomain tests α β t \ twoBlockTraceWallIntersections α β t,
      TwoBlockSpectra α β (hornTraceChart t x) :=
    ⟨z₀, ⟨hz₀, fun h ↦ hOff (twoBlockTraceWallIntersections_subset_walls α β t h)⟩, hReal⟩
  have hAll := twoBlockSpectra_of_open_convex_traceDomain (α := α) (β := β) (t := t) rfl
    (isOpen_traceUpperStrictDomain tests α β t) (convex_traceUpperStrictDomain tests α β t)
    (fun _ hx ↦ ⟨hx.1.antitone, hx.2.1⟩) hSeed (hCross hα hβ hα₀ hβ₀)
  simpa only [hChart] using hAll z hz

private theorem padSpectrum_weighted_add {g n : ℕ} (a b : ℝ) (x y : Fin g → ℝ) :
    padSpectrum (n := n) (a • x + b • y) = a • padSpectrum x + b • padSpectrum y := by
  funext i
  by_cases hi : i.val < g
  · simp only [padSpectrum, dite_eq_left hi, Pi.add_apply, Pi.smul_apply]
  · simp only [padSpectrum, dite_eq_right hi, Pi.add_apply, Pi.smul_apply, smul_zero, add_zero]

private theorem upper_bound_weighted_add {n r₁ r₂ : ℕ} (w : TraceUpperTest n) (a b : ℝ)
    (α α' : Fin r₁ → ℝ) (β β' : Fin r₂ → ℝ) :
    w.bound (a • α + b • α') (a • β + b • β') = a * w.bound α β + b * w.bound α' β' := by
  simp only [TraceUpperTest.bound, padSpectrum_weighted_add, sum_weighted_add]
  ring

/-- A family of proper upper tests characterizes actual spectra if the
tests are necessary and realized nonlocal points in its strict domain
admit local crossings. -/
theorem twoBlockSpectra_iff_trace_and_upperTests_of_wallCrossings (hp : 0 < p)
    (hProper : ∀ w ∈ tests, w.Proper)
    (hNec : ∀ (a : Fin p → ℝ) (b : Fin (q + 1) → ℝ) (c : Fin (p + q + 1) → ℝ),
      TwoBlockSpectra a b c → TraceUpperTests tests a b c)
    (hCross : TraceUpperWallCrossings p q tests)
    (hα : Antitone α) (hβ : Antitone β) (hγ : Antitone γ)
    (hα₀ : ∀ i, 0 ≤ α i) (hβ₀ : ∀ j, 0 ≤ β j) (hγ₀ : ∀ k, 0 ≤ γ k) :
    TwoBlockSpectra α β γ ↔ TraceCondition α β γ ∧ TraceUpperTests tests α β γ := by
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
    exists_realized_traceUpperStrictDomain_off_walls hp hαSeed hβSeed hαSeedPos hβSeedPos
      hProper (hNec α₀ β₀)
  let γ₀ := hornTraceChart t₀ z₀
  have hγSeed : StrictTraceUpperOutput tests α₀ β₀ γ₀ := hz₀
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
    apply twoBlockSpectra_of_strictUpperOutput_of_wallCrossings hp hProper hCross
      (strictAnti_weighted_add hα hαSeed ha.le hb) (strictAnti_weighted_add hβ hβSeed ha.le hb)
      (pos_weighted_add hα₀ hαSeedPos ha.le hb) (pos_weighted_add hβ₀ hβSeedPos ha.le hb)
      (hNec α' β') hTrace'
    refine ⟨strictAnti_weighted_add hγ hγSeed.1 ha.le hb,
      pos_weighted_add hγ₀ hγSeed.2.1 ha.le hb, ?_⟩
    intro w hw
    change (∑ k ∈ w.output, (a • γ + b • γ₀) k) <
      w.bound (a • α + b • α₀) (a • β + b • β₀)
    rw [sum_weighted_add, upper_bound_weighted_add]
    exact weighted_add_lt ha.le hb (hTests w hw) (hγSeed.2.2 w hw)
  exact closure_minimal hSeg (isClosed_twoBlockSpectra p (q + 1))
    (segment_subset_closure_openSegment (left_mem_segment ℝ P Q))

end QtSelection.LR.Horn
