import QtSelection.Geometry.HamiltonianFlow.ComplexFlow
import QtSelection.Geometry.HamiltonianFlow.LinearVariationStability
import QtSelection.Geometry.HamiltonianFlow.UniformLinearization

/-!
# Differentiability of the local flow in the initial point
-/

open Filter Metric Set
open scoped NNReal Topology

namespace QtSelection.Geometry.HamiltonianFlow

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
variable [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
variable [CompleteSpace E]

/-- On a compact convex confinement region the local derivatives of all
nearby time maps are the solutions of a common variational problem. -/
theorem exists_timeMapDerivatives_of_compact_confinement
    {v : E → E} {D : E → E →L[𝕜] E} {φ : E × ℝ → E}
    {S U : Set E} {r : ℝ} {K : ℝ≥0} (hr : 0 < r)
    (hOpen : IsOpen S) (hCompact : IsCompact U) (hConvex : Convex ℝ U)
    (hD : ∀ z ∈ U, HasFDerivAt v (D z) z) (hCont : ContinuousOn D U)
    (hBound : ∀ z ∈ U, ‖D z‖ ≤ K)
    (hFlow : ∀ y ∈ S, φ (y, 0) = y ∧ ∀ s ∈ Ioo (-r) r,
      HasDerivAt (fun u ↦ φ (y, u)) (v (φ (y, s))) s ∧ φ (y, s) ∈ U) :
    ∃ ε > (0 : ℝ), ε < r ∧ ∃ W : E → ℝ → E →L[𝕜] E,
      ∀ x ∈ S, W x 0 = ContinuousLinearMap.id 𝕜 E ∧ ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt (W x) ((D (φ (x, t))).comp (W x t)) t ∧
        HasFDerivAt (fun y ↦ φ (y, t)) (W x t) x := by
  classical
  obtain ⟨ε, hε, hεr, hExist⟩ := exists_linearVariation_of_continuousOn_Ioo (𝕜 := 𝕜) (E := E)
    hr K.coe_nonneg
  have hSub : Ioo (-ε) ε ⊆ Ioo (-r) r := Ioo_subset_Ioo (neg_le_neg hεr.le) hεr.le
  have hLip : LipschitzOnWith K v U :=
    hConvex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun z hz ↦ (hD z hz).hasFDerivWithinAt) (fun z hz ↦ hBound z hz)
  have hVariation (x : E) (hx : x ∈ S) :
      ∃ W : ℝ → E →L[𝕜] E, W 0 = ContinuousLinearMap.id 𝕜 E ∧
        ∀ t ∈ Ioo (-ε) ε, HasDerivAt W ((D (φ (x, t))).comp (W t)) t := by
    have hContPath : ContinuousOn (fun t ↦ φ (x, t)) (Ioo (-r) r) :=
      HasDerivAt.continuousOn fun t ht ↦ ((hFlow x hx).2 t ht).1
    have hPath : MapsTo (fun t ↦ φ (x, t)) (Ioo (-r) r) U :=
      fun t ht ↦ ((hFlow x hx).2 t ht).2
    exact hExist (fun t ↦ D (φ (x, t))) (hCont.comp hContPath hPath)
      (fun t ht ↦ hBound _ (hPath ht))
  choose W hW using hVariation
  let W' (x : E) : ℝ → E →L[𝕜] E := if hx : x ∈ S then W x hx else fun _ ↦ 0
  refine ⟨ε, hε, hεr, W', fun x hx ↦ ?_⟩
  rw [show W' x = W x hx from dite_eq_left hx]
  refine ⟨(hW x hx).1, fun t ht ↦ ⟨(hW x hx).2 t ht, ?_⟩⟩
  apply hasFDerivAt_timeMap_of_variation (hOpen.mem_nhds hx)
    (fun y hy ↦ ⟨(hFlow y hy).1, fun s hs ↦ ((hFlow y hy).2 s (hSub hs)).1⟩)
    (hW x hx).1 (hW x hx).2 (fun s hs ↦ hBound _ ((hFlow x hx).2 s (hSub hs)).2) _ ht
  intro c hc
  exact (eventually_uniform_remainder_along_flow
    hCompact hConvex hD hCont hLip (hOpen.mem_nhds hx) hFlow hc).mono
      fun _ hy s hs ↦ hy s (hSub hs)

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- A jointly continuous local family of integral curves can be confined
to any prescribed neighborhood by shrinking its common domain. -/
theorem exists_flowDomain_within
    {φ : E × ℝ → E} {x₀ : E} {U : Set E} {r : ℝ}
    (hr : 0 < r) (hInit : φ (x₀, 0) = x₀)
    (hCont : ContinuousOn φ (ball x₀ r ×ˢ Ioo (-r) r)) (hU : U ∈ 𝓝 x₀) :
    ∃ d > (0 : ℝ), d < r ∧ ∀ x ∈ ball x₀ d, ∀ t ∈ Ioo (-d) d, φ (x, t) ∈ U := by
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hAt : ContinuousAt φ (x₀, 0) :=
    hCont.continuousAt (prod_mem_nhds_iff.mpr ⟨ball_mem_nhds x₀ hr, isOpen_Ioo.mem_nhds h0⟩)
  have hOut : ∀ᶠ p in 𝓝 (x₀, 0), φ p ∈ U := hAt (hInit.symm ▸ hU)
  obtain ⟨a, ha, hSmall⟩ := eventually_prod_ball hOut
  let d := min a (r / 2)
  have hda : d ≤ a := min_le_left _ _
  refine ⟨d, lt_min ha (half_pos hr), (min_le_right _ _).trans_lt (half_lt_self hr), ?_⟩
  intro x hx t ht
  exact hSmall x (ball_subset_ball hda hx) t (Ioo_subset_Ioo (neg_le_neg hda) hda ht)

/-- Every local flow of a continuously differentiable field has
differentiable time maps on a possibly smaller common domain. -/
theorem exists_timeMapDerivatives_of_localFlow [ProperSpace E]
    {v : E → E} {φ : E × ℝ → E} {x₀ : E} {r : ℝ} (hr : 0 < r)
    (hv : ContDiffAt 𝕜 1 v x₀)
    (hCont : ContinuousOn φ (ball x₀ r ×ˢ Ioo (-r) r))
    (hFlow : ∀ x ∈ ball x₀ r, φ (x, 0) = x ∧ ∀ t ∈ Ioo (-r) r,
      HasDerivAt (fun s ↦ φ (x, s)) (v (φ (x, t))) t) :
    ∃ ε > (0 : ℝ), ε < r ∧ ∃ W : E → ℝ → E →L[𝕜] E,
      (∀ x ∈ ball x₀ ε, W x 0 = ContinuousLinearMap.id 𝕜 E ∧ ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt (W x) ((fderiv 𝕜 v (φ (x, t))).comp (W x t)) t ∧
        HasFDerivAt (fun y ↦ φ (y, t)) (W x t) x) ∧
      (∀ t ∈ Ioo (-ε) ε, ContinuousOn (fun x ↦ W x t) (ball x₀ ε)) := by
  let D := fderiv 𝕜 v
  let K : ℝ≥0 := ‖D x₀‖₊ + 1
  have hDCont : ContinuousAt D x₀ := hv.continuousAt_fderiv (by norm_num)
  have hBound : ∀ᶠ z in 𝓝 x₀, ‖D z‖ ≤ K :=
    (hDCont.nnnorm.eventually_lt continuousAt_const (show ‖D x₀‖₊ < K by simp [K])).mono
      fun _ hz ↦ hz.le
  obtain ⟨a, ha, hSmall⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hv.eventually (by norm_num)).and hBound)
  let U := closedBall x₀ (a / 2)
  have hInside : U ⊆ ball x₀ a := closedBall_subset_ball (half_lt_self ha)
  have hDiffOn : ContDiffOn 𝕜 1 v (ball x₀ a) :=
    fun z hz ↦ (hSmall z hz).1.contDiffWithinAt
  have hDOn : ContinuousOn D U :=
    (hDiffOn.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hInside
  have hDAt (z : E) (hz : z ∈ U) : HasFDerivAt v (D z) z :=
    ((hSmall z (hInside hz)).1.differentiableAt (by norm_num)).hasFDerivAt
  obtain ⟨d, hd, hdr, hWithin⟩ := exists_flowDomain_within hr
    (hFlow x₀ (mem_ball_self hr)).1 hCont (closedBall_mem_nhds x₀ (half_pos ha))
  have hTime : Ioo (-d) d ⊆ Ioo (-r) r := Ioo_subset_Ioo (neg_le_neg hdr.le) hdr.le
  have hRestricted (x : E) (hx : x ∈ ball x₀ d) :
      φ (x, 0) = x ∧ ∀ t ∈ Ioo (-d) d,
        HasDerivAt (fun s ↦ φ (x, s)) (v (φ (x, t))) t ∧ φ (x, t) ∈ U := by
    obtain ⟨h0, hCurve⟩ := hFlow x (ball_subset_ball hdr.le hx)
    exact ⟨h0, fun t ht ↦ ⟨hCurve t (hTime ht), hWithin x hx t ht⟩⟩
  obtain ⟨ε, hε, hεd, W, hW⟩ := exists_timeMapDerivatives_of_compact_confinement
    (K := K) hd isOpen_ball (isCompact_closedBall x₀ _) (convex_closedBall x₀ _)
    hDAt hDOn (fun z hz ↦ (hSmall z (hInside hz)).2) hRestricted
  let η := ε / 2
  let B := closedBall x₀ η
  have hη : 0 < η := half_pos hε
  have hηε : η < ε := half_lt_self hε
  have hηd : η < d := hηε.trans hεd
  have hB : B ⊆ ball x₀ d := closedBall_subset_ball hηd
  have hI : Icc (-η) η ⊆ Ioo (-d) d := Icc_subset_Ioo (neg_lt_neg hηd) hηd
  have hIε : Ioo (-η) η ⊆ Ioo (-ε) ε := Ioo_subset_Ioo (neg_le_neg hηε.le) hηε.le
  let coef (x : E) (s : ℝ) := D (φ (x, s))
  have hCoefCont : ContinuousOn (Function.uncurry coef) (B ×ˢ Icc (-η) η) :=
    hDOn.comp (hCont.mono (Set.prod_mono (hB.trans (ball_subset_ball hdr.le)) (hI.trans hTime)))
      (fun p hp ↦ hWithin p.1 (hB hp.1) p.2 (hI hp.2))
  have hUCont : UniformContinuousOn (Function.uncurry coef) (B ×ˢ Icc (-η) η) :=
    ((isCompact_closedBall x₀ η).prod isCompact_Icc).uniformContinuousOn_of_continuous hCoefCont
  have hW₀ (x : E) (hx : x ∈ B) : W x 0 = ContinuousLinearMap.id 𝕜 E := (hW x (hB hx)).1
  have hWder (x : E) (hx : x ∈ B) (s : ℝ) (hs : s ∈ Ioo (-η) η) :
      HasDerivAt (W x) ((coef x s).comp (W x s)) s :=
    ((hW x (hB hx)).2 s (hIε hs)).1
  have hCoeff (x : E) (hx : x ∈ B) (s : ℝ) (hs : s ∈ Ioo (-η) η) :
      ‖coef x s‖ ≤ K := (hSmall _ (hInside (hWithin x (hB hx) s (hI (Ioo_subset_Icc_self hs))))).2
  refine ⟨η, hη, hηd.trans hdr, W, ?_, ?_⟩
  · intro x hx
    have h := hW x (hB (ball_subset_closedBall hx))
    exact ⟨h.1, fun t ht ↦ h.2 t (hIε ht)⟩
  · intro t ht
    have hUniform := uniformContinuousOn_linearVariation K.coe_nonneg hUCont hCoeff hW₀ hWder ht
    exact hUniform.continuousOn.mono ball_subset_closedBall

/-- Fixed-time maps of a local flow are continuously differentiable in the
initial value on one common smaller product neighborhood. -/
theorem exists_contDiffOn_timeMaps_of_localFlow [ProperSpace E]
    {v : E → E} {φ : E × ℝ → E} {x₀ : E} {r : ℝ} (hr : 0 < r)
    (hv : ContDiffAt 𝕜 1 v x₀)
    (hCont : ContinuousOn φ (ball x₀ r ×ˢ Ioo (-r) r))
    (hFlow : ∀ x ∈ ball x₀ r, φ (x, 0) = x ∧ ∀ t ∈ Ioo (-r) r,
      HasDerivAt (fun s ↦ φ (x, s)) (v (φ (x, t))) t) :
    ∃ ε > (0 : ℝ), ε < r ∧ ∀ t ∈ Ioo (-ε) ε,
      ContDiffOn 𝕜 1 (fun x ↦ φ (x, t)) (ball x₀ ε) := by
  obtain ⟨ε, hε, hεr, W, hW, hWCont⟩ := exists_timeMapDerivatives_of_localFlow hr hv hCont hFlow
  refine ⟨ε, hε, hεr, fun t ht ↦ ?_⟩
  have hDerivative (x : E) (hx : x ∈ ball x₀ ε) :
      HasFDerivAt (fun y ↦ φ (y, t)) (W x t) x := ((hW x hx).2 t ht).2
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) isOpen_ball).mpr
  refine ⟨fun x hx ↦ (hDerivative x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact contDiffOn_zero.mpr ((hWCont t ht).congr fun x hx ↦ (hDerivative x hx).fderiv)


end QtSelection.Geometry.HamiltonianFlow
