import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Uniform local existence for the variational equation

A continuous bounded path of endomorphisms has a fundamental solution near time
zero. The time interval depends only on the bound and the coefficient interval.
-/

open Metric Set
open scoped NNReal Topology

namespace QtSelection.Geometry.HamiltonianFlow

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

/-- For all coefficient paths bounded by the same constant, the
variational equations have an identity-initialized solution on a common
closed interval. The derivative is a real-time derivative of continuous
`𝕜`-linear endomorphisms. -/
theorem exists_linearVariationOn {δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧
      ∀ D : ℝ → E →L[𝕜] E, ContinuousOn D (Icc (-δ) δ) →
      (∀ t ∈ Icc (-δ) δ, ‖D t‖ ≤ K) →
      ∃ W : ℝ → E →L[𝕜] E, W 0 = ContinuousLinearMap.id 𝕜 E ∧
        ∀ t ∈ Icc (-ε) ε, HasDerivWithinAt W ((D t).comp (W t)) (Icc (-ε) ε) t := by
  let ε := min δ (1 / (2 * (K + 1)))
  have hLpos : 0 < 2 * (K + 1) := by positivity
  have hε : 0 < ε := lt_min hδ (div_pos zero_lt_one hLpos)
  have hεδ : ε ≤ δ := min_le_left _ _
  have hScale : 2 * (K + 1) * ε ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hLpos).mp (min_le_right δ (1 / (2 * (K + 1))))
  refine ⟨ε, hε, hεδ, fun D hD hBound ↦ ?_⟩
  let t₀ : Icc (-ε) ε := ⟨0, by constructor <;> linarith⟩
  let I := ContinuousLinearMap.id 𝕜 E
  let L : ℝ≥0 := ⟨2 * (K + 1), hLpos.le⟩
  let κ : ℝ≥0 := ⟨K, hK⟩
  have hInterval : Icc (-ε) ε ⊆ Icc (-δ) δ :=
    Icc_subset_Icc (neg_le_neg hεδ) hεδ
  have hPicard : IsPicardLindelof (fun t A ↦ (D t).comp A) t₀ I 1 0 L κ := by
    constructor
    · intro t ht
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro A B
      rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
      exact ((D t).opNorm_comp_le (A - B)).trans
        (mul_le_mul_of_nonneg_right (hBound t (hInterval ht)) (norm_nonneg _))
    · intro A _
      exact (hD.mono hInterval).clm_comp continuousOn_const
    · intro t ht A hA
      have hNear : ‖A - I‖ ≤ 1 := by simpa only [mem_closedBall, dist_eq_norm, NNReal.coe_one] using hA
      have hNorm : ‖A‖ ≤ 2 := by
        calc
          ‖A‖ ≤ ‖A - I‖ + ‖I‖ := norm_le_norm_sub_add _ _
          _ ≤ 1 + 1 := add_le_add hNear ContinuousLinearMap.norm_id_le
          _ = 2 := by norm_num
      calc
        ‖(D t).comp A‖ ≤ ‖D t‖ * ‖A‖ := (D t).opNorm_comp_le A
        _ ≤ K * 2 := mul_le_mul (hBound t (hInterval ht)) hNorm (norm_nonneg _) hK
        _ ≤ L := by change K * 2 ≤ 2 * (K + 1); linarith
    · change 2 * (K + 1) * max (ε - 0) (0 - -ε) ≤ 1 - 0
      simpa only [sub_zero, zero_sub, neg_neg, max_self] using hScale
  exact hPicard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- The fundamental solution is differentiable on the interior of the
common interval. -/
theorem exists_linearVariation {δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧
      ∀ D : ℝ → E →L[𝕜] E, ContinuousOn D (Icc (-δ) δ) →
      (∀ t ∈ Icc (-δ) δ, ‖D t‖ ≤ K) →
      ∃ W : ℝ → E →L[𝕜] E, W 0 = ContinuousLinearMap.id 𝕜 E ∧
        ∀ t ∈ Ioo (-ε) ε, HasDerivAt W ((D t).comp (W t)) t := by
  obtain ⟨ε, hε, hεδ, hW⟩ := exists_linearVariationOn (𝕜 := 𝕜) (E := E) hδ hK
  refine ⟨ε, hε, hεδ, fun D hD hBound ↦ ?_⟩
  obtain ⟨W, h₀, hDeriv⟩ := hW D hD hBound
  exact ⟨W, h₀, fun t ht ↦ (hDeriv t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)⟩

/-- The coefficient bound may be given only on an open symmetric interval.
The common solution interval is then strictly shorter than that interval. -/
theorem exists_linearVariation_of_continuousOn_Ioo {δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
      ∀ D : ℝ → E →L[𝕜] E, ContinuousOn D (Ioo (-δ) δ) →
      (∀ t ∈ Ioo (-δ) δ, ‖D t‖ ≤ K) →
      ∃ W : ℝ → E →L[𝕜] E, W 0 = ContinuousLinearMap.id 𝕜 E ∧
        ∀ t ∈ Ioo (-ε) ε, HasDerivAt W ((D t).comp (W t)) t := by
  obtain ⟨ε, hε, hεδ, hW⟩ := exists_linearVariation (𝕜 := 𝕜) (E := E) (half_pos hδ) hK
  have hHalf : δ / 2 < δ := half_lt_self hδ
  have hInterval : Icc (-(δ / 2)) (δ / 2) ⊆ Ioo (-δ) δ :=
    Icc_subset_Ioo (neg_lt_neg hHalf) hHalf
  exact ⟨ε, hε, hεδ.trans_lt hHalf, fun D hD hBound ↦
    hW D (hD.mono hInterval) (fun t ht ↦ hBound t (hInterval ht))⟩

omit [CompleteSpace E] in
/-- Applying the fundamental solution to an initial vector commutes with
the real-time derivative. -/
theorem hasDerivAt_linearVariation_apply {W : ℝ → E →L[𝕜] E}
    {D : E →L[𝕜] E} {t : ℝ} (hW : HasDerivAt W (D.comp (W t)) t) (x : E) :
    HasDerivAt (fun s ↦ W s x) (D (W t x)) t :=
  ((ContinuousLinearMap.apply 𝕜 E x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hW

end QtSelection.Geometry.HamiltonianFlow
