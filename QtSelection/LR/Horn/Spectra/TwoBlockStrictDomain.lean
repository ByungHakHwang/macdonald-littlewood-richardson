import QtSelection.LR.Horn.Spectra.TwoBlockSeed
import QtSelection.LR.Horn.Spectra.TwoBlockTraceGluing

/-!
# The strict two-block Horn domain

Proper nonempty Horn tests cut out the strict region in the fixed-trace
chart. A local realization away from all partial traces belongs to this
region whenever realizations satisfy the weak tests.
-/

noncomputable section

open Filter Set
open scoped ComplexOrder Topology

namespace QtSelection.LR.Horn

variable {p q : ℕ}

private abbrev TwoBlockHornTest (p q : ℕ) :=
  {w : Finset (Fin p) × Finset (Fin (q + 1)) × Finset (Fin (p + q + 1)) //
    0 < w.2.2.card ∧ w.2.2.card < p + q + 1 ∧ w.2.2.card = w.1.card + w.2.1.card ∧
    0 < coefficient (pi w.1) (pi w.2.1) (pi w.2.2)}

/-- Strict output ordering, positivity, and strict inequalities for the
nonempty proper output subsets in the Horn test. -/
def StrictTwoBlockOutput (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (γ : Fin (p + q + 1) → ℝ) : Prop :=
  StrictAnti γ ∧ (∀ k, 0 < γ k) ∧
    ∀ I J K, 0 < K.card → K.card < p + q + 1 → K.card = I.card + J.card →
      0 < coefficient (pi I) (pi J) (pi K) →
      (∑ i ∈ I, α i) + (∑ j ∈ J, β j) < ∑ k ∈ K, γ k

/-- Fixed-trace coordinates for the strict two-block Horn domain. -/
def twoBlockStrictDomain (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) (t : ℝ) :
    Set (HornTraceCoordinate (p + q)) :=
  {z | StrictTwoBlockOutput α β (hornTraceChart t z)}

theorem isOpen_strictAnti_chart (n : ℕ) (t : ℝ) :
    IsOpen {z : HornTraceCoordinate n | StrictAnti (hornTraceChart t z)} := by
  have he : {z : HornTraceCoordinate n | StrictAnti (hornTraceChart t z)} =
      ⋂ i : Fin n, {z | hornTraceChart t z i.succ < hornTraceChart t z i.castSucc} := by
    ext z
    simp only [mem_ofPred_eq, Fin.strictAnti_iff_succ_lt, mem_iInter]
  rw [he]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt
    ((continuous_apply i.succ).comp (continuous_hornTraceChart t))
    ((continuous_apply i.castSucc).comp (continuous_hornTraceChart t))

theorem isOpen_positive_chart (n : ℕ) (t : ℝ) :
    IsOpen {z : HornTraceCoordinate n | ∀ k, 0 < hornTraceChart t z k} := by
  have he : {z : HornTraceCoordinate n | ∀ k, 0 < hornTraceChart t z k} =
      ⋂ k : Fin (n + 1), {z | 0 < hornTraceChart t z k} := by
    ext z
    simp
  rw [he]
  exact isOpen_iInter_of_finite fun k ↦ isOpen_lt continuous_const
    ((continuous_apply k).comp (continuous_hornTraceChart t))

theorem isOpen_twoBlockStrictDomain (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) (t : ℝ) :
    IsOpen (twoBlockStrictDomain α β t) := by
  let U (w : TwoBlockHornTest p q) : Set (HornTraceCoordinate (p + q)) :=
    {z | (∑ i ∈ w.val.1, α i) + ∑ j ∈ w.val.2.1, β j <
      hornPartialTrace w.val.2.2 (hornTraceChart t z)}
  have he : twoBlockStrictDomain α β t =
      {z | StrictAnti (hornTraceChart t z)} ∩
      {z | ∀ k, 0 < hornTraceChart t z k} ∩ ⋂ w, U w := by
    ext z
    constructor
    · rintro ⟨hOrder, hPos, hTest⟩
      exact ⟨⟨hOrder, hPos⟩, mem_iInter.mpr fun w ↦
        hTest _ _ _ w.property.1 w.property.2.1 w.property.2.2.1 w.property.2.2.2⟩
    · rintro ⟨⟨hOrder, hPos⟩, hTest⟩
      exact ⟨hOrder, hPos, fun I J K hPos hLt hCard hLR ↦
        mem_iInter.mp hTest ⟨(I, J, K), hPos, hLt, hCard, hLR⟩⟩
  rw [he]
  exact ((isOpen_strictAnti_chart (p + q) t).inter (isOpen_positive_chart (p + q) t)).inter
    (isOpen_iInter_of_finite fun w ↦ isOpen_lt continuous_const
      ((hornPartialTrace w.val.2.2).continuous_of_finiteDimensional.comp (continuous_hornTraceChart t)))

theorem convex_twoBlockStrictDomain (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) (t : ℝ) :
    Convex ℝ (twoBlockStrictDomain α β t) := by
  intro z hz x hx a b ha hb hab
  obtain ⟨hOz, hPz, hTz⟩ := (show StrictTwoBlockOutput α β (hornTraceChart t z) from hz)
  obtain ⟨hOx, hPx, hTx⟩ := (show StrictTwoBlockOutput α β (hornTraceChart t x) from hx)
  change StrictTwoBlockOutput α β (hornTraceChart t (a • z + b • x))
  rw [hornTraceChart_affine t z x hab]
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    exact affine_lt ha hb hab (hOz hij) (hOx hij)
  · intro i
    change 0 < a * hornTraceChart t z i + b * hornTraceChart t x i
    simpa only [mul_zero, add_zero] using affine_lt ha hb hab (hPz i) (hPx i)
  · intro I J K hK hLt hCard hLR
    have hh := affine_lt ha hb hab (hTz I J K hK hLt hCard hLR)
      (hTx I J K hK hLt hCard hLR)
    rw [← add_mul, hab, one_mul] at hh
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum] using hh

/-- A realized positive strictly ordered spectrum off the partial-trace walls
has strict Horn tests when all realizations satisfy the weak tests. -/
theorem strictTwoBlockOutput_of_realization_off_walls {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} {t : ℝ} {z : HornTraceCoordinate (p + q)}
    (hOff : z ∉ twoBlockTraceWalls α β t)
    (hReal : TwoBlockSpectra α β (hornTraceChart t z))
    (hOrder : StrictAnti (hornTraceChart t z)) (hPos : ∀ i, 0 < hornTraceChart t z i)
    (hTests : TwoBlockInequalities α β (hornTraceChart t z)) :
    StrictTwoBlockOutput α β (hornTraceChart t z) := by
  refine ⟨hOrder, hPos, fun I J K hK hLt hCard hLR ↦ ?_⟩
  refine lt_of_le_of_ne (hTests I J K hCard hLR) ?_
  intro he
  obtain ⟨w, hw⟩ := (hasTwoBlockAdditivePartialTraces_iff_exists_active
    (twoBlockSpectra_trace hReal)).mp ⟨I, J, K, hK, hLt, hCard, he.symm⟩
  exact hOff (mem_iUnion.mpr ⟨w, hw⟩)

/-- The descending positive list of length `n` starting at `n`. -/
def descendingPositiveList (n : ℕ) : Fin n → ℝ :=
  fun i ↦ (n : ℝ) - (i.val : ℝ)

theorem descendingPositiveList_pos {n : ℕ} (i : Fin n) :
    0 < descendingPositiveList n i := by
  change 0 < (n : ℝ) - (i.val : ℝ)
  exact sub_pos.mpr (by exact_mod_cast i.isLt)

theorem strictAnti_descendingPositiveList (n : ℕ) : StrictAnti (descendingPositiveList n) := by
  intro i j hij
  change (n : ℝ) - (j.val : ℝ) < (n : ℝ) - (i.val : ℝ)
  exact sub_lt_sub_left (by exact_mod_cast (hij : i.val < j.val)) _

private theorem descendingDirection_last_neg {n : ℕ} (hn : 0 < n) :
    hornTraceChart 0 (descendingPositiveList n) (Fin.last n) < 0 := by
  rw [hornTraceChart, Fin.snoc_last, zero_sub, neg_lt_zero]
  exact Finset.sum_pos (fun i _ ↦ descendingPositiveList_pos i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

private theorem strictAnti_descendingDirection {n : ℕ} (hn : 0 < n) :
    StrictAnti (hornTraceChart 0 (descendingPositiveList n)) := by
  intro i j hij
  revert i
  refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · intro i hi
    obtain ⟨k, hk⟩ := Fin.eq_castSucc_of_ne_last hi.ne
    rw [← hk]
    have hPos : 0 < hornTraceChart 0 (descendingPositiveList n) k.castSucc := by
      simpa only [hornTraceChart, Fin.snoc_castSucc] using descendingPositiveList_pos k
    exact (descendingDirection_last_neg hn).trans hPos
  · intro i hi
    obtain ⟨k, hk⟩ := Fin.eq_castSucc_of_ne_last (hi.trans (Fin.castSucc_lt_last j)).ne
    rw [← hk] at hi ⊢
    simpa only [hornTraceChart, Fin.snoc_castSucc] using
      strictAnti_descendingPositiveList n (Fin.castSucc_lt_castSucc_iff.mp hi)

private theorem hornTraceChart_line {n : ℕ} (t : ℝ) (z u : HornTraceCoordinate n) (s : ℝ) :
    hornTraceChart t (z + s • u) = hornTraceChart t z + s • hornTraceChart 0 u := by
  rw [hornTraceChart_eq_add_origin t (z + s • u), hornTraceChart_eq_add_origin t z]
  change hornTraceLinear n (z + s • u) + hornTraceChart t 0 =
    hornTraceLinear n z + hornTraceChart t 0 + s • hornTraceLinear n u
  rw [map_add, map_smul, add_right_comm]

/-- Simple positive inputs admit a simple positive realized point away from
all partial-trace walls. -/
theorem exists_realized_twoBlock_output_off_walls {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (hp : 0 < p) (hα : StrictAnti α) (hβ : StrictAnti β)
    (hα₀ : ∀ i, 0 < α i) (hβ₀ : ∀ i, 0 < β i) :
    let t := (∑ i, α i) + ∑ j, β j
    ∃ z : HornTraceCoordinate (p + q),
      StrictAnti (hornTraceChart t z) ∧ (∀ i, 0 < hornTraceChart t z i) ∧
      z ∉ twoBlockTraceWalls α β t ∧ TwoBlockSpectra α β (hornTraceChart t z) := by
  let t := (∑ i, α i) + ∑ j, β j
  obtain ⟨γ, hReal, hLocal⟩ := exists_locally_realized_twoBlock_output_of_strictAnti
    hp (Nat.zero_lt_succ q) hα hβ hα₀ hβ₀
  have hOrder : Antitone γ := by
    obtain ⟨A, B, hA, hB, _, _, hS⟩ := hReal
    rw [← hS]
    exact sortedSpectrum_antitone (hA.add hB).isHermitian
  let z₀ := hornTraceProjection γ
  have hChart : hornTraceChart t z₀ = γ := hornTraceChart_projection (twoBlockSpectra_trace hReal).symm
  rw [← hChart] at hLocal
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp
    (hornTraceChart_tendsto_within_twoBlockTrace (α := α) (β := β) rfl z₀ hLocal)
  let u := descendingPositiveList (p + q)
  let f (s : ℝ) := z₀ + s • u
  have hF : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hF₀ : f 0 = z₀ := by simp [f]
  have hTend : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 z₀) :=
    hF₀ ▸ hF.continuousAt.continuousWithinAt
  have hInBall : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s ∈ Metric.ball z₀ r :=
    hTend (Metric.ball_mem_nhds _ hr)
  have hRight : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have hRank : 0 < p + q := by omega
  have hLine (s : ℝ) : hornTraceChart t (f s) = γ + s • hornTraceChart 0 u := by
    change hornTraceChart t (z₀ + s • u) = _
    rw [hornTraceChart_line, hChart]
  have hStrict (s : ℝ) (hs : 0 < s) : StrictAnti (hornTraceChart t (f s)) := by
    rw [hLine]
    intro i j hij
    exact add_lt_add_of_le_of_lt (hOrder hij.le)
      (mul_lt_mul_of_pos_left (strictAnti_descendingDirection hRank hij) hs)
  have hγLast : 0 < γ (Fin.last (p + q)) := by
    obtain ⟨s, hs, hsBall⟩ := (hRight.and hInBall).exists
    have hLast := (twoBlockSpectra_nonnegative (hBall hsBall (hStrict s hs).antitone)).2.2
      (Fin.last (p + q))
    rw [hLine] at hLast
    change 0 ≤ γ (Fin.last (p + q)) + s * hornTraceChart 0 u (Fin.last (p + q)) at hLast
    linarith only [hLast, mul_neg_of_pos_of_neg hs (descendingDirection_last_neg hRank)]
  let V := {z : HornTraceCoordinate (p + q) | ∀ k, 0 < hornTraceChart t z k}
  have hV := isOpen_positive_chart (p + q) t
  have hz₀ : z₀ ∈ V := by
    intro i
    rw [hChart]
    exact hγLast.trans_le (hOrder (Fin.le_last i))
  have hInV : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s ∈ V := hTend (hV.mem_nhds hz₀)
  obtain ⟨s, hs, hsBall, hsV⟩ := (hRight.and (hInBall.and hInV)).exists
  let U := Metric.ball z₀ r ∩ {z | StrictAnti (hornTraceChart t z)} ∩ V
  have hU : IsOpen U :=
    (Metric.isOpen_ball.inter (isOpen_strictAnti_chart (p + q) t)).inter hV
  obtain ⟨z, hzU, hzOff⟩ := (dense_compl_twoBlockTraceWalls α β t).inter_open_nonempty U hU
    ⟨f s, ⟨⟨hsBall, hStrict s hs⟩, hsV⟩⟩
  exact ⟨z, hzU.1.2, hzU.2, hzOff, hBall hzU.1.1 hzU.1.2.antitone⟩

/-- Weak necessity supplies a realized point in the strict two-block Horn
domain, away from all partial-trace walls. -/
theorem exists_realized_twoBlockStrictDomain_off_walls {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (hp : 0 < p) (hα : StrictAnti α) (hβ : StrictAnti β)
    (hα₀ : ∀ i, 0 < α i) (hβ₀ : ∀ i, 0 < β i)
    (hTests : ∀ γ, TwoBlockSpectra α β γ → TwoBlockInequalities α β γ) :
    let t := (∑ i, α i) + ∑ j, β j
    ∃ z ∈ twoBlockStrictDomain α β t, z ∉ twoBlockTraceWalls α β t ∧
      TwoBlockSpectra α β (hornTraceChart t z) := by
  obtain ⟨z, hzOrder, hzPos, hzOff, hzReal⟩ :=
    exists_realized_twoBlock_output_off_walls hp hα hβ hα₀ hβ₀
  exact ⟨z, strictTwoBlockOutput_of_realization_off_walls hzOff hzReal hzOrder hzPos
    (hTests _ hzReal), hzOff, hzReal⟩

end QtSelection.LR.Horn
