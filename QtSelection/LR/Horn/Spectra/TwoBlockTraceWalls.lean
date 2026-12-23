import QtSelection.LR.Horn.Spectra.HornTraceChart
import QtSelection.LR.Horn.Spectra.TwoBlockWalls

/-!
# Partial-trace walls for two blocks

The last output index fixes an orientation for each wall, using complements
in the fixed-trace slice. Distinct directions have codimension-two
intersections, whose deletion preserves connectedness.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace QtSelection.LR.Horn

variable {p q : ℕ}

/-- A normalized partial trace is indexed by two input subsets and an output
subset containing the final index. -/
abbrev TwoBlockTraceWall (p q : ℕ) :=
  {w : Finset (Fin p) × Finset (Fin (q + 1)) × HornWallDirection (Fin.last (p + q)) //
    w.2.2.val.card = w.1.card + w.2.1.card}

namespace TwoBlockTraceWall

def direction (w : TwoBlockTraceWall p q) : HornWallDirection (Fin.last (p + q)) :=
  w.val.2.2

def constant (w : TwoBlockTraceWall p q) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) : ℝ :=
  (∑ i ∈ w.val.1, α i) + ∑ j ∈ w.val.2.1, β j

def Active (w : TwoBlockTraceWall p q) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (g : Fin (p + q + 1) → ℝ) : Prop :=
  (∑ k ∈ w.direction.val, g k) = w.constant α β

def level (w : TwoBlockTraceWall p q) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) (t : ℝ) : ℝ :=
  w.constant α β - ∑ k ∈ w.direction.val, hornTraceChart t 0 k

theorem active_chart_iff (w : TwoBlockTraceWall p q) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (t : ℝ) (z : HornTraceCoordinate (p + q)) :
    w.Active α β (hornTraceChart t z) ↔ hornWallNormal w.direction.val z = w.level α β t := by
  unfold Active level
  rw [hornPartialTrace_chart, eq_sub_iff_add_eq]

theorem isClosed_active_chart (w : TwoBlockTraceWall p q) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (t : ℝ) : IsClosed {z | w.Active α β (hornTraceChart t z)} := by
  simp_rw [active_chart_iff]
  exact isClosed_eq (hornWallNormal w.direction.val).continuous_of_finiteDimensional continuous_const

end TwoBlockTraceWall

private theorem sum_complements_eq {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    {g : Fin (p + q + 1) → ℝ} {I : Finset (Fin p)} {J : Finset (Fin (q + 1))}
    {K : Finset (Fin (p + q + 1))} (hTrace : TraceCondition α β g)
    (h : (∑ k ∈ K, g k) = (∑ i ∈ I, α i) + ∑ j ∈ J, β j) :
    (∑ k ∈ Kᶜ, g k) = (∑ i ∈ Iᶜ, α i) + ∑ j ∈ Jᶜ, β j := by
  have hK := Finset.sum_compl_add_sum K g
  have hI := Finset.sum_compl_add_sum I α
  have hJ := Finset.sum_compl_add_sum J β
  unfold TraceCondition at hTrace
  linarith only [hTrace, hK, hI, hJ, h]

/-- Every proper nonempty additive partial trace has a normalized wall
with the original output subset or its complement. -/
theorem exists_twoBlockTraceWall {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    {I : Finset (Fin p)} {J : Finset (Fin (q + 1))} {K : Finset (Fin (p + q + 1))}
    (hPos : 0 < K.card) (hLt : K.card < p + q + 1) (hCard : K.card = I.card + J.card) :
    ∃ w : TwoBlockTraceWall p q, (w.direction.val = K ∨ w.direction.val = Kᶜ) ∧
      ∀ g, TraceCondition α β g →
        (w.Active α β g ↔ (∑ k ∈ K, g k) = (∑ i ∈ I, α i) + ∑ j ∈ J, β j) := by
  have hNe : K ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ, Fintype.card_fin] at hLt
    exact (lt_irrefl _ hLt)
  by_cases ha : Fin.last (p + q) ∈ K
  · exact ⟨⟨(I, J, ⟨K, ha, hNe⟩), hCard⟩, Or.inl rfl, fun _ _ ↦ Iff.rfl⟩
  · have hKNonempty := Finset.card_pos.mp hPos
    have hCompNe := (Finset.compl_ne_univ_iff_nonempty K).mpr hKNonempty
    have hCompCard : Kᶜ.card = Iᶜ.card + Jᶜ.card := by
      have hI := I.card_le_univ
      have hJ := J.card_le_univ
      simp only [Finset.card_compl, Fintype.card_fin] at hI hJ ⊢
      omega
    refine ⟨⟨(Iᶜ, Jᶜ, ⟨Kᶜ, Finset.mem_compl.mpr ha, hCompNe⟩), hCompCard⟩, Or.inr rfl, ?_⟩
    intro g hg
    change (∑ k ∈ Kᶜ, g k) = (∑ i ∈ Iᶜ, α i) + ∑ j ∈ Jᶜ, β j ↔ _
    exact ⟨fun h ↦ by simpa using sum_complements_eq hg h, sum_complements_eq hg⟩

theorem hasTwoBlockAdditivePartialTraces_iff_exists_active {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    {g : Fin (p + q + 1) → ℝ} (hg : TraceCondition α β g) :
    HasTwoBlockAdditivePartialTraces α β g ↔ ∃ w : TwoBlockTraceWall p q, w.Active α β g := by
  constructor
  · rintro ⟨I, J, K, hPos, hLt, hCard, he⟩
    obtain ⟨w, _, hw⟩ := exists_twoBlockTraceWall (α := α) (β := β) hPos hLt hCard
    exact ⟨w, (hw g hg).mpr he⟩
  · rintro ⟨w, hw⟩
    refine ⟨w.val.1, w.val.2.1, w.direction.val,
      Finset.card_pos.mpr ⟨_, w.direction.property.1⟩, ?_, w.property, hw⟩
    change w.direction.val.card < p + q + 1
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_lt_card (Finset.ssubset_univ_iff.mpr w.direction.property.2)

abbrev TwoBlockTraceWallPair (p q : ℕ) :=
  {ws : TwoBlockTraceWall p q × TwoBlockTraceWall p q // ws.1.direction ≠ ws.2.direction}

/-- The union of the normalized partial-trace walls in the fixed-trace chart. -/
def twoBlockTraceWalls (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) (t : ℝ) :
    Set (HornTraceCoordinate (p + q)) :=
  ⋃ w : TwoBlockTraceWall p q, {z | w.Active α β (hornTraceChart t z)}

/-- Intersections of walls with distinct directions in the fixed-trace chart. -/
def twoBlockTraceWallIntersections (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) (t : ℝ) :
    Set (HornTraceCoordinate (p + q)) :=
  ⋃ ws : TwoBlockTraceWallPair p q,
    {z | ws.val.1.Active α β (hornTraceChart t z) ∧ ws.val.2.Active α β (hornTraceChart t z)}

theorem twoBlockTraceWallIntersections_subset_walls (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (t : ℝ) : twoBlockTraceWallIntersections α β t ⊆ twoBlockTraceWalls α β t := by
  intro z hz
  obtain ⟨ws, h, _⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨ws.val.1, h⟩

theorem dense_compl_twoBlockTraceWalls (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) (t : ℝ) :
    Dense (twoBlockTraceWalls α β t)ᶜ := by
  simp_rw [twoBlockTraceWalls, TwoBlockTraceWall.active_chart_iff]
  exact dense_compl_iUnion_linearFibres _ _ fun w ↦ surjective_hornWallNormal w.direction

private theorem twoBlockTraceWallIntersections_eq_fibres (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (t : ℝ) :
    twoBlockTraceWallIntersections α β t = ⋃ ws : TwoBlockTraceWallPair p q,
      {z | ((hornWallNormal ws.val.1.direction.val).prod (hornWallNormal ws.val.2.direction.val)) z =
        (ws.val.1.level α β t, ws.val.2.level α β t)} := by
  ext z
  simp only [twoBlockTraceWallIntersections, mem_iUnion, mem_ofPred_eq,
    TwoBlockTraceWall.active_chart_iff, LinearMap.prod_apply, Function.prod_apply, Prod.mk.injEq]

theorem isPathConnected_diff_twoBlockTraceWallIntersections (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) (t : ℝ) {D : Set (HornTraceCoordinate (p + q))}
    (hOpen : IsOpen D) (hConv : Convex ℝ D) (hNe : D.Nonempty) :
    IsPathConnected (D \ twoBlockTraceWallIntersections α β t) := by
  rw [twoBlockTraceWallIntersections_eq_fibres]
  exact isPathConnected_open_convex_diff_iUnion_codimTwoFibres _ _
    (fun ws ↦ surjective_hornWallNormal_prod ws.property) hOpen hConv hNe

theorem subset_closure_diff_twoBlockTraceWallIntersections (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) (t : ℝ) {D : Set (HornTraceCoordinate (p + q))}
    (hOpen : IsOpen D) : D ⊆ closure (D \ twoBlockTraceWallIntersections α β t) := by
  intro z hz
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨x, hx, hxU⟩ :=
    (dense_compl_twoBlockTraceWalls α β t).inter_nhds_nonempty (inter_mem hU (hOpen.mem_nhds hz))
  exact ⟨x, hxU.1, hxU.2, fun h ↦ hx (twoBlockTraceWallIntersections_subset_walls α β t h)⟩

/-- Every wall active sufficiently close to a point is already active at that point. -/
theorem eventually_active_twoBlockTraceWall_subset (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (t : ℝ) (z : HornTraceCoordinate (p + q)) :
    ∀ᶠ z' in 𝓝 z, ∀ w : TwoBlockTraceWall p q,
      w.Active α β (hornTraceChart t z') → w.Active α β (hornTraceChart t z) := by
  let W := {w : TwoBlockTraceWall p q // ¬ w.Active α β (hornTraceChart t z)}
  let U := ⋂ w : W, {z' | ¬ w.val.Active α β (hornTraceChart t z')}
  have hOpen : IsOpen U :=
    isOpen_iInter_of_finite fun w ↦ (w.val.isClosed_active_chart α β t).isOpen_compl
  filter_upwards [hOpen.mem_nhds (mem_iInter.mpr fun w ↦ w.property)] with z' hz' w hw'
  by_contra hw
  exact mem_iInter.mp hz' ⟨w, hw⟩ hw'

/-- Near an isolated active wall, every additive partial trace lies on the
same affine hyperplane. -/
theorem eventually_no_partial_traces_off_twoBlockTraceWall {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} {t : ℝ} (ht : (∑ i, α i) + ∑ j, β j = t)
    {z : HornTraceCoordinate (p + q)} (hz : z ∉ twoBlockTraceWallIntersections α β t)
    {w : TwoBlockTraceWall p q} (hw : w.Active α β (hornTraceChart t z)) :
    ∀ᶠ z' in 𝓝 z, ¬ w.Active α β (hornTraceChart t z') →
      ¬ HasTwoBlockAdditivePartialTraces α β (hornTraceChart t z') := by
  filter_upwards [eventually_active_twoBlockTraceWall_subset α β t z] with z' hz' hn hPartial
  have hTrace : TraceCondition α β (hornTraceChart t z') :=
    ht.trans (hornTraceChart_trace t z').symm
  obtain ⟨v, hv'⟩ := (hasTwoBlockAdditivePartialTraces_iff_exists_active hTrace).mp hPartial
  have hv := hz' v hv'
  have hDir : w.direction = v.direction := by
    by_contra h
    exact hz (mem_iUnion.mpr ⟨⟨(w, v), h⟩, hw, hv⟩)
  unfold TwoBlockTraceWall.Active at hw hv hv' hn
  have hConst : w.constant α β = v.constant α β := by rw [← hw, hDir, hv]
  exact hn (by simpa only [hDir, hConst] using hv')

end QtSelection.LR.Horn
