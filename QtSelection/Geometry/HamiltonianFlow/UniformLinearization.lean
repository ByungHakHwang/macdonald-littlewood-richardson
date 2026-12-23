import QtSelection.Geometry.HamiltonianFlow.VariationalEstimate

/-!
# Uniform first-order remainders along compactly confined flows
-/

open Filter Metric Set
open scoped NNReal Topology

namespace QtSelection.Geometry.HamiltonianFlow

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
variable [NormedSpace 𝕜 E] [NormedSpace ℝ E]

/-- On a compact convex set, a continuous field of Fréchet derivatives
controls two-point first-order remainders uniformly. -/
theorem uniform_linearization_on_compact_convex {v : E → E} {D : E → E →L[𝕜] E}
    {U : Set E} (hCompact : IsCompact U) (hConvex : Convex ℝ U)
    (hD : ∀ z ∈ U, HasFDerivAt v (D z) z) (hCont : ContinuousOn D U)
    {c : ℝ} (hc : 0 < c) :
    ∃ δ > (0 : ℝ), ∀ x ∈ U, ∀ y ∈ U, dist y x < δ →
      ‖v y - v x - D x (y - x)‖ ≤ c * ‖y - x‖ := by
  obtain ⟨δ, hδ, hClose⟩ := Metric.uniformContinuousOn_iff.mp
    (hCompact.uniformContinuousOn_of_continuous hCont) c hc
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
  let V := U ∩ ball x δ
  have hV : Convex ℝ V := hConvex.inter (convex_ball _ _)
  let f (z : E) := v z - D x z
  have hf (z : E) (hz : z ∈ V) : HasFDerivWithinAt f (D z - D x) V z :=
    ((hD z hz.1).sub (D x).hasFDerivAt).hasFDerivWithinAt
  have hBound (z : E) (hz : z ∈ V) : ‖D z - D x‖ ≤ c := by
    rw [← dist_eq_norm]
    exact (hClose z hz.1 x hx hz.2).le
  have hM := hV.norm_image_sub_le_of_norm_hasFDerivWithin_le hf hBound
    ⟨hx, mem_ball_self hδ⟩ ⟨hy, hxy⟩
  have he : f y - f x = v y - v x - D x (y - x) := by
    simp only [f, map_sub]
    abel
  rwa [he] at hM

/-- A field Lipschitz on the entire region of two trajectories gives a
uniform local estimate on their separation, in both time directions. -/
theorem norm_timeMap_sub_le_of_lipschitzOn {v : E → E} {φ : E × ℝ → E}
    {U S : Set E} {r : ℝ} {K : ℝ≥0} (hLip : LipschitzOnWith K v U)
    (hFlow : ∀ x ∈ S, φ (x, 0) = x ∧ ∀ s ∈ Ioo (-r) r,
      HasDerivAt (fun u ↦ φ (x, u)) (v (φ (x, s))) s ∧ φ (x, s) ∈ U)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) {t : ℝ} (ht : t ∈ Ioo (-r) r) :
    ‖φ (y, t) - φ (x, t)‖ ≤ Real.exp (K * r) * ‖y - x‖ := by
  let f (s : ℝ) := φ (y, s) - φ (x, s)
  let df (s : ℝ) := v (φ (y, s)) - v (φ (x, s))
  have hDeriv (s : ℝ) (hs : s ∈ Ioo (-r) r) : HasDerivAt f (df s) s :=
    ((hFlow y hy).2 s hs).1.sub ((hFlow x hx).2 s hs).1
  have hBound (s : ℝ) (hs : s ∈ Ioo (-r) r) : ‖df s‖ ≤ K * ‖f s‖ + 0 := by
    rw [add_zero]
    exact hLip.norm_sub_le ((hFlow y hy).2 s hs).2 ((hFlow x hx).2 s hs).2
  have hG := norm_le_gronwallBound_of_deriv_le_symmetric hDeriv
    (show ‖f 0‖ ≤ ‖y - x‖ by simp [f, (hFlow y hy).1, (hFlow x hx).1]) hBound ht
  rw [gronwallBound_ε0, mul_comm] at hG
  apply hG.trans
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (abs_lt.mpr ht).le K.coe_nonneg

/-- Compact confinement and a spatial Lipschitz bound supply the uniform
remainder hypothesis needed for the variational equation. -/
theorem eventually_uniform_remainder_along_flow {v : E → E} {D : E → E →L[𝕜] E}
    {φ : E × ℝ → E} {U S : Set E} {x : E} {r : ℝ} {K : ℝ≥0}
    (hCompact : IsCompact U) (hConvex : Convex ℝ U)
    (hD : ∀ z ∈ U, HasFDerivAt v (D z) z) (hCont : ContinuousOn D U)
    (hLip : LipschitzOnWith K v U) (hS : S ∈ 𝓝 x)
    (hFlow : ∀ y ∈ S, φ (y, 0) = y ∧ ∀ s ∈ Ioo (-r) r,
      HasDerivAt (fun u ↦ φ (y, u)) (v (φ (y, s))) s ∧ φ (y, s) ∈ U)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ y in 𝓝 x, ∀ s ∈ Ioo (-r) r,
      ‖v (φ (y, s)) - v (φ (x, s)) - D (φ (x, s)) (φ (y, s) - φ (x, s))‖ ≤ c * ‖y - x‖ := by
  let L := Real.exp (K * r)
  have hL : 0 < L := Real.exp_pos _
  obtain ⟨δ, hδ, hLinear⟩ :=
    uniform_linearization_on_compact_convex hCompact hConvex hD hCont (div_pos hc hL)
  have hBall : ball x (δ / L) ∈ 𝓝 x := ball_mem_nhds _ (div_pos hδ hL)
  filter_upwards [hS, hBall] with y hy hyClose
  intro s hs
  have hx : x ∈ S := mem_of_mem_nhds hS
  have hFlowL := norm_timeMap_sub_le_of_lipschitzOn hLip hFlow hx hy hs
  have habs : ‖y - x‖ < δ / L := by rwa [mem_ball, dist_eq_norm] at hyClose
  have hSmall : dist (φ (y, s)) (φ (x, s)) < δ := by
    rw [dist_eq_norm]
    have hProduct : L * ‖y - x‖ < δ := by
      rw [mul_comm]
      exact (lt_div_iff₀ hL).mp habs
    exact hFlowL.trans_lt hProduct
  have hRem := hLinear (φ (x, s)) ((hFlow x hx).2 s hs).2
    (φ (y, s)) ((hFlow y hy).2 s hs).2 hSmall
  refine hRem.trans ?_
  calc
    c / L * ‖φ (y, s) - φ (x, s)‖ ≤ c / L * (L * ‖y - x‖) :=
      mul_le_mul_of_nonneg_left hFlowL (div_nonneg hc.le hL.le)
    _ = c * ‖y - x‖ := by rw [← mul_assoc, div_mul_cancel₀ _ hL.ne']

end QtSelection.Geometry.HamiltonianFlow
