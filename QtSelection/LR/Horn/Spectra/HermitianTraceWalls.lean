import QtSelection.LR.Horn.Spectra.HornTraceChart
import QtSelection.LR.Horn.Spectra.SpectralWalls

/-!
# Partial-trace walls for Hermitian spectra

The last output index fixes an orientation for each wall, using complements
in the fixed-trace slice. Distinct directions have codimension-two
intersections, whose deletion preserves connectedness.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace QtSelection.LR.Horn

variable {n : ℕ}

/-- A normalized partial trace is indexed by two input subsets and an output
subset containing the final index. -/
abbrev HermitianTraceWall (n : ℕ) :=
  {w : Finset (Fin (n + 1)) × Finset (Fin (n + 1)) × HornWallDirection (Fin.last n) //
    w.1.card = w.2.1.card ∧ w.1.card = w.2.2.val.card}

namespace HermitianTraceWall

def direction (w : HermitianTraceWall n) : HornWallDirection (Fin.last n) :=
  w.val.2.2

def constant (w : HermitianTraceWall n) (α : Fin (n + 1) → ℝ) (β : Fin (n + 1) → ℝ) : ℝ :=
  (∑ i ∈ w.val.1, α i) + ∑ j ∈ w.val.2.1, β j

def Active (w : HermitianTraceWall n) (α : Fin (n + 1) → ℝ) (β : Fin (n + 1) → ℝ)
    (g : Fin (n + 1) → ℝ) : Prop :=
  (∑ k ∈ w.direction.val, g k) = w.constant α β

def level (w : HermitianTraceWall n) (α : Fin (n + 1) → ℝ) (β : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  w.constant α β - ∑ k ∈ w.direction.val, hornTraceChart t 0 k

theorem active_chart_iff (w : HermitianTraceWall n) (α : Fin (n + 1) → ℝ) (β : Fin (n + 1) → ℝ)
    (t : ℝ) (z : HornTraceCoordinate n) :
    w.Active α β (hornTraceChart t z) ↔ hornWallNormal w.direction.val z = w.level α β t := by
  unfold Active level
  rw [hornPartialTrace_chart, eq_sub_iff_add_eq]

theorem isClosed_active_chart (w : HermitianTraceWall n) (α : Fin (n + 1) → ℝ) (β : Fin (n + 1) → ℝ)
    (t : ℝ) : IsClosed {z | w.Active α β (hornTraceChart t z)} := by
  simp_rw [active_chart_iff]
  exact isClosed_eq (hornWallNormal w.direction.val).continuous_of_finiteDimensional continuous_const

end HermitianTraceWall

private theorem sum_complements_eq {α : Fin (n + 1) → ℝ} {β : Fin (n + 1) → ℝ}
    {g : Fin (n + 1) → ℝ} {I : Finset (Fin (n + 1))} {J : Finset (Fin (n + 1))}
    {K : Finset (Fin (n + 1))} (hTrace : TraceCondition α β g)
    (h : (∑ k ∈ K, g k) = (∑ i ∈ I, α i) + ∑ j ∈ J, β j) :
    (∑ k ∈ Kᶜ, g k) = (∑ i ∈ Iᶜ, α i) + ∑ j ∈ Jᶜ, β j := by
  have hK := Finset.sum_compl_add_sum K g
  have hI := Finset.sum_compl_add_sum I α
  have hJ := Finset.sum_compl_add_sum J β
  unfold TraceCondition at hTrace
  linarith only [hTrace, hK, hI, hJ, h]

/-- Every proper nonempty additive partial trace has a normalized wall
with the original output subset or its complement. -/
theorem exists_hermitianTraceWall {α : Fin (n + 1) → ℝ} {β : Fin (n + 1) → ℝ}
    {I : Finset (Fin (n + 1))} {J : Finset (Fin (n + 1))} {K : Finset (Fin (n + 1))}
    (hPos : 0 < K.card) (hLt : K.card < n + 1) (hIJ : I.card = J.card) (hIK : I.card = K.card) :
    ∃ w : HermitianTraceWall n, (w.direction.val = K ∨ w.direction.val = Kᶜ) ∧
      ∀ g, TraceCondition α β g →
        (w.Active α β g ↔ (∑ k ∈ K, g k) = (∑ i ∈ I, α i) + ∑ j ∈ J, β j) := by
  have hNe : K ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ, Fintype.card_fin] at hLt
    exact (lt_irrefl _ hLt)
  by_cases ha : Fin.last n ∈ K
  · exact ⟨⟨(I, J, ⟨K, ha, hNe⟩), hIJ, hIK⟩, Or.inl rfl, fun _ _ ↦ Iff.rfl⟩
  · have hKNonempty := Finset.card_pos.mp hPos
    have hCompNe := (Finset.compl_ne_univ_iff_nonempty K).mpr hKNonempty
    have hCompIJ : Iᶜ.card = Jᶜ.card := by simp [Finset.card_compl, hIJ]
    have hCompIK : Iᶜ.card = Kᶜ.card := by simp [Finset.card_compl, hIK]
    refine ⟨⟨(Iᶜ, Jᶜ, ⟨Kᶜ, Finset.mem_compl.mpr ha, hCompNe⟩), hCompIJ, hCompIK⟩, Or.inr rfl, ?_⟩
    intro g hg
    change (∑ k ∈ Kᶜ, g k) = (∑ i ∈ Iᶜ, α i) + ∑ j ∈ Jᶜ, β j ↔ _
    exact ⟨fun h ↦ by simpa using sum_complements_eq hg h, sum_complements_eq hg⟩

theorem hasAdditivePartialTraces_iff_exists_active {α : Fin (n + 1) → ℝ} {β : Fin (n + 1) → ℝ}
    {g : Fin (n + 1) → ℝ} (hg : TraceCondition α β g) :
    HasAdditivePartialTraces α β g ↔ ∃ w : HermitianTraceWall n, w.Active α β g := by
  constructor
  · rintro ⟨I, J, K, hPos, hLt, hIJ, hIK, he⟩
    obtain ⟨w, _, hw⟩ := exists_hermitianTraceWall (α := α) (β := β) (hIK ▸ hPos) (hIK ▸ hLt) hIJ hIK
    exact ⟨w, (hw g hg).mpr he⟩
  · rintro ⟨w, hw⟩
    have hIK : w.val.1.card = w.direction.val.card := w.property.2
    have hPos : 0 < w.direction.val.card := Finset.card_pos.mpr ⟨_, w.direction.property.1⟩
    have hLt : w.direction.val.card < n + 1 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_lt_card (Finset.ssubset_univ_iff.mpr w.direction.property.2)
    exact ⟨w.val.1, w.val.2.1, w.direction.val, hIK.symm ▸ hPos, hIK.symm ▸ hLt,
      w.property.1, hIK, hw⟩

abbrev HermitianTraceWallPair (n : ℕ) :=
  {ws : HermitianTraceWall n × HermitianTraceWall n // ws.1.direction ≠ ws.2.direction}

/-- The union of the normalized partial-trace walls in the fixed-trace chart. -/
def hermitianTraceWalls (α : Fin (n + 1) → ℝ) (β : Fin (n + 1) → ℝ) (t : ℝ) :
    Set (HornTraceCoordinate n) :=
  ⋃ w : HermitianTraceWall n, {z | w.Active α β (hornTraceChart t z)}

/-- Intersections of walls with distinct directions in the fixed-trace chart. -/
def hermitianTraceWallIntersections (α : Fin (n + 1) → ℝ) (β : Fin (n + 1) → ℝ) (t : ℝ) :
    Set (HornTraceCoordinate n) :=
  ⋃ ws : HermitianTraceWallPair n,
    {z | ws.val.1.Active α β (hornTraceChart t z) ∧ ws.val.2.Active α β (hornTraceChart t z)}

theorem hermitianTraceWallIntersections_subset_walls (α : Fin (n + 1) → ℝ) (β : Fin (n + 1) → ℝ)
    (t : ℝ) : hermitianTraceWallIntersections α β t ⊆ hermitianTraceWalls α β t := by
  intro z hz
  obtain ⟨ws, h, _⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨ws.val.1, h⟩

theorem dense_compl_hermitianTraceWalls (α : Fin (n + 1) → ℝ) (β : Fin (n + 1) → ℝ) (t : ℝ) :
    Dense (hermitianTraceWalls α β t)ᶜ := by
  simp_rw [hermitianTraceWalls, HermitianTraceWall.active_chart_iff]
  exact dense_compl_iUnion_linearFibres _ _ fun w ↦ surjective_hornWallNormal w.direction

private theorem hermitianTraceWallIntersections_eq_fibres (α : Fin (n + 1) → ℝ) (β : Fin (n + 1) → ℝ)
    (t : ℝ) :
    hermitianTraceWallIntersections α β t = ⋃ ws : HermitianTraceWallPair n,
      {z | ((hornWallNormal ws.val.1.direction.val).prod (hornWallNormal ws.val.2.direction.val)) z =
        (ws.val.1.level α β t, ws.val.2.level α β t)} := by
  ext z
  simp only [hermitianTraceWallIntersections, mem_iUnion, mem_ofPred_eq,
    HermitianTraceWall.active_chart_iff, LinearMap.prod_apply, Function.prod_apply, Prod.mk.injEq]

theorem isPathConnected_diff_hermitianTraceWallIntersections (α : Fin (n + 1) → ℝ)
    (β : Fin (n + 1) → ℝ) (t : ℝ) {D : Set (HornTraceCoordinate n)}
    (hOpen : IsOpen D) (hConv : Convex ℝ D) (hNe : D.Nonempty) :
    IsPathConnected (D \ hermitianTraceWallIntersections α β t) := by
  rw [hermitianTraceWallIntersections_eq_fibres]
  exact isPathConnected_open_convex_diff_iUnion_codimTwoFibres _ _
    (fun ws ↦ surjective_hornWallNormal_prod ws.property) hOpen hConv hNe

theorem subset_closure_diff_hermitianTraceWallIntersections (α : Fin (n + 1) → ℝ)
    (β : Fin (n + 1) → ℝ) (t : ℝ) {D : Set (HornTraceCoordinate n)}
    (hOpen : IsOpen D) : D ⊆ closure (D \ hermitianTraceWallIntersections α β t) := by
  intro z hz
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨x, hx, hxU⟩ :=
    (dense_compl_hermitianTraceWalls α β t).inter_nhds_nonempty (inter_mem hU (hOpen.mem_nhds hz))
  exact ⟨x, hxU.1, hxU.2, fun h ↦ hx (hermitianTraceWallIntersections_subset_walls α β t h)⟩

/-- Every wall active sufficiently close to a point is already active at that point. -/
theorem eventually_active_hermitianTraceWall_subset (α : Fin (n + 1) → ℝ) (β : Fin (n + 1) → ℝ)
    (t : ℝ) (z : HornTraceCoordinate n) :
    ∀ᶠ z' in 𝓝 z, ∀ w : HermitianTraceWall n,
      w.Active α β (hornTraceChart t z') → w.Active α β (hornTraceChart t z) := by
  let W := {w : HermitianTraceWall n // ¬ w.Active α β (hornTraceChart t z)}
  let U := ⋂ w : W, {z' | ¬ w.val.Active α β (hornTraceChart t z')}
  have hOpen : IsOpen U :=
    isOpen_iInter_of_finite fun w ↦ (w.val.isClosed_active_chart α β t).isOpen_compl
  filter_upwards [hOpen.mem_nhds (mem_iInter.mpr fun w ↦ w.property)] with z' hz' w hw'
  by_contra hw
  exact mem_iInter.mp hz' ⟨w, hw⟩ hw'

/-- Near an isolated active wall, every additive partial trace lies on the
same affine hyperplane. -/
theorem eventually_no_partial_traces_off_hermitianTraceWall {α : Fin (n + 1) → ℝ}
    {β : Fin (n + 1) → ℝ} {t : ℝ} (ht : (∑ i, α i) + ∑ j, β j = t)
    {z : HornTraceCoordinate n} (hz : z ∉ hermitianTraceWallIntersections α β t)
    {w : HermitianTraceWall n} (hw : w.Active α β (hornTraceChart t z)) :
    ∀ᶠ z' in 𝓝 z, ¬ w.Active α β (hornTraceChart t z') →
      ¬ HasAdditivePartialTraces α β (hornTraceChart t z') := by
  filter_upwards [eventually_active_hermitianTraceWall_subset α β t z] with z' hz' hn hPartial
  have hTrace : TraceCondition α β (hornTraceChart t z') :=
    ht.trans (hornTraceChart_trace t z').symm
  obtain ⟨v, hv'⟩ := (hasAdditivePartialTraces_iff_exists_active hTrace).mp hPartial
  have hv := hz' v hv'
  have hDir : w.direction = v.direction := by
    by_contra h
    exact hz (mem_iUnion.mpr ⟨⟨(w, v), h⟩, hw, hv⟩)
  unfold HermitianTraceWall.Active at hw hv hv' hn
  have hConst : w.constant α β = v.constant α β := by rw [← hw, hDir, hv]
  exact hn (by simpa only [hDir, hConst] using hv')

end QtSelection.LR.Horn
