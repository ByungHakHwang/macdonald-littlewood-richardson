import QtSelection.Geometry.HamiltonianFlow.VariationalEstimate

/-!
# Stability of the linear variational equation

Fundamental solutions with bounded coefficients have a uniform norm bound,
and a uniform change of the coefficients controls the difference of their
fundamental solutions. These estimates apply to both signs of time.
-/

open Metric Set
open scoped Topology

namespace QtSelection.Geometry.HamiltonianFlow

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- The fundamental solution at time `t` has operator norm at most
`exp (K * |t|)` when its coefficient has norm at most `K`. -/
theorem norm_le_exp_of_linearVariation {D W : ℝ → E →L[𝕜] E} {r K t : ℝ}
    (hD : ∀ s ∈ Ioo (-r) r, ‖D s‖ ≤ K)
    (h₀ : W 0 = ContinuousLinearMap.id 𝕜 E)
    (hW : ∀ s ∈ Ioo (-r) r, HasDerivAt W ((D s).comp (W s)) s)
    (ht : t ∈ Ioo (-r) r) :
    ‖W t‖ ≤ Real.exp (K * |t|) := by
  have hNorm₀ : ‖W 0‖ ≤ 1 := by rw [h₀]; exact ContinuousLinearMap.norm_id_le
  have hBound (s : ℝ) (hs : s ∈ Ioo (-r) r) : ‖(D s).comp (W s)‖ ≤ K * ‖W s‖ + 0 := by
    rw [add_zero]
    exact ((D s).opNorm_comp_le (W s)).trans
      (mul_le_mul_of_nonneg_right (hD s hs) (norm_nonneg _))
  simpa only [gronwallBound_ε0, one_mul] using
    norm_le_gronwallBound_of_deriv_le_symmetric hW hNorm₀ hBound ht

/-- On the whole symmetric interval of radius `r`, the operator norm of
the fundamental solution is at most `exp (K * r)`. -/
theorem norm_le_exp_radius_of_linearVariation {D W : ℝ → E →L[𝕜] E} {r K t : ℝ}
    (hK : 0 ≤ K) (hD : ∀ s ∈ Ioo (-r) r, ‖D s‖ ≤ K)
    (h₀ : W 0 = ContinuousLinearMap.id 𝕜 E)
    (hW : ∀ s ∈ Ioo (-r) r, HasDerivAt W ((D s).comp (W s)) s)
    (ht : t ∈ Ioo (-r) r) :
    ‖W t‖ ≤ Real.exp (K * r) :=
  (norm_le_exp_of_linearVariation hD h₀ hW ht).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨ht.1.le, ht.2.le⟩) hK))

/-- Two variational solutions initialized at the identity differ by at most
a constant times the supremum norm of their coefficient difference.
The constant depends only on the coefficient bound and the time radius. -/
theorem norm_sub_le_of_linearVariation {D₁ D₂ W₁ W₂ : ℝ → E →L[𝕜] E}
    {r K η t : ℝ} (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hD₁ : ∀ s ∈ Ioo (-r) r, ‖D₁ s‖ ≤ K) (hD₂ : ∀ s ∈ Ioo (-r) r, ‖D₂ s‖ ≤ K)
    (hDiff : ∀ s ∈ Ioo (-r) r, ‖D₁ s - D₂ s‖ ≤ η)
    (h₀₁ : W₁ 0 = ContinuousLinearMap.id 𝕜 E) (h₀₂ : W₂ 0 = ContinuousLinearMap.id 𝕜 E)
    (hW₁ : ∀ s ∈ Ioo (-r) r, HasDerivAt W₁ ((D₁ s).comp (W₁ s)) s)
    (hW₂ : ∀ s ∈ Ioo (-r) r, HasDerivAt W₂ ((D₂ s).comp (W₂ s)) s)
    (ht : t ∈ Ioo (-r) r) :
    ‖W₁ t - W₂ t‖ ≤ η * (Real.exp (K * r) * gronwallBound 0 K 1 r) := by
  let difference (s : ℝ) := W₁ s - W₂ s
  let derivative (s : ℝ) := (D₁ s).comp (W₁ s) - (D₂ s).comp (W₂ s)
  have hDeriv (s : ℝ) (hs : s ∈ Ioo (-r) r) :
      HasDerivAt difference (derivative s) s :=
    (hW₁ s hs).sub (hW₂ s hs)
  have hInitial : ‖difference 0‖ ≤ 0 := by simp [difference, h₀₁, h₀₂]
  have hError (s : ℝ) (hs : s ∈ Ioo (-r) r) :
      ‖derivative s‖ ≤ K * ‖difference s‖ + η * Real.exp (K * r) := by
    have hIdentity :
        derivative s = (D₁ s).comp (difference s) + (D₁ s - D₂ s).comp (W₂ s) := by
      simp only [derivative, difference, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
      abel
    rw [hIdentity]
    exact (norm_add_le _ _).trans (add_le_add
      (((D₁ s).opNorm_comp_le (difference s)).trans
        (mul_le_mul_of_nonneg_right (hD₁ s hs) (norm_nonneg _)))
      (((D₁ s - D₂ s).opNorm_comp_le (W₂ s)).trans
        (mul_le_mul (hDiff s hs) (norm_le_exp_radius_of_linearVariation hK hD₂ h₀₂ hW₂ hs)
          (norm_nonneg _) hη)))
  calc
    ‖W₁ t - W₂ t‖ ≤ gronwallBound 0 K (η * Real.exp (K * r)) |t| :=
      norm_le_gronwallBound_of_deriv_le_symmetric hDeriv hInitial hError ht
    _ ≤ gronwallBound 0 K (η * Real.exp (K * r)) r :=
      gronwallBound_mono le_rfl (by positivity) hK (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
    _ = η * (Real.exp (K * r) * gronwallBound 0 K 1 r) := by
      by_cases h : K = 0
      · simp [gronwallBound, h]
      · simp [gronwallBound, h, div_eq_mul_inv]
        ring

/-- Uniform continuity of a bounded coefficient family on the space-time
product gives uniform continuity of its fundamental solutions in the
parameter at each fixed interior time. -/
theorem uniformContinuousOn_linearVariation {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {D W : X → ℝ → E →L[𝕜] E} {r K t : ℝ}
    (hK : 0 ≤ K) (hD : UniformContinuousOn (Function.uncurry D) (S ×ˢ Icc (-r) r))
    (hBound : ∀ x ∈ S, ∀ s ∈ Ioo (-r) r, ‖D x s‖ ≤ K)
    (h₀ : ∀ x ∈ S, W x 0 = ContinuousLinearMap.id 𝕜 E)
    (hW : ∀ x ∈ S, ∀ s ∈ Ioo (-r) r, HasDerivAt (W x) ((D x s).comp (W x s)) s)
    (ht : t ∈ Ioo (-r) r) :
    UniformContinuousOn (fun x ↦ W x t) S := by
  rw [Metric.uniformContinuousOn_iff] at hD ⊢
  intro ε hε
  let C := Real.exp (K * r) * gronwallBound 0 K 1 r
  let B := max C 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  let η := ε / (2 * B)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hUniform⟩ := hD η hη
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
  have hDiff (s : ℝ) (hs : s ∈ Ioo (-r) r) : ‖D x s - D y s‖ ≤ η := by
    have hPair : dist (x, s) (y, s) < δ := by
      simpa only [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg (x := x) (y := y))] using hxy
    simpa only [Function.uncurry_apply_pair, dist_eq_norm] using
      (hUniform (x, s) ⟨hx, Ioo_subset_Icc_self hs⟩ (y, s) ⟨hy, Ioo_subset_Icc_self hs⟩ hPair).le
  rw [dist_eq_norm]
  calc
    ‖W x t - W y t‖ ≤ η * C :=
      norm_sub_le_of_linearVariation hK hη.le (hBound x hx) (hBound y hy) hDiff
        (h₀ x hx) (h₀ y hy) (hW x hx) (hW y hy) ht
    _ ≤ η * B := mul_le_mul_of_nonneg_left (le_max_left _ _) hη.le
    _ = ε / 2 := by
      dsimp [η]
      rw [div_mul_eq_mul_div, mul_comm ε B, mul_comm (2 : ℝ) B, mul_div_mul_left _ _ hB.ne']
    _ < ε := half_lt_self hε

end QtSelection.Geometry.HamiltonianFlow
