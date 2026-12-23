import QtSelection.Geometry.HamiltonianFlow.LinearVariation
import Mathlib.Analysis.ODE.Gronwall

/-!
# Differentiating an initial point by the variational equation
-/

open Filter Set
open scoped Topology

namespace QtSelection.Geometry.HamiltonianFlow

variable {E : Type*} [NormedAddCommGroup E]

section TimeEstimate

variable [NormedSpace ℝ E]

private theorem norm_le_gronwallBound_of_deriv_le_nonnegative {f df : ℝ → E}
    {r δ K ε t : ℝ}
    (hf : ∀ s ∈ Ioo (-r) r, HasDerivAt f (df s) s)
    (h₀ : ‖f 0‖ ≤ δ) (hBound : ∀ s ∈ Ioo (-r) r, ‖df s‖ ≤ K * ‖f s‖ + ε)
    (ht : t ∈ Ioo (-r) r) (ht₀ : 0 ≤ t) :
    ‖f t‖ ≤ gronwallBound δ K ε t := by
  have hSub : Icc (0 : ℝ) t ⊆ Ioo (-r) r := fun s hs ↦
    ⟨by linarith [ht.2, hs.1], hs.2.trans_lt ht.2⟩
  have hc := HasDerivAt.continuousOn fun s hs ↦ hf s (hSub hs)
  have hdf (s : ℝ) (hs : s ∈ Ico 0 t) : HasDerivWithinAt f (df s) (Ici s) s :=
    (hf s (hSub (Ico_subset_Icc_self hs))).hasDerivWithinAt
  simpa only [sub_zero] using
    norm_le_gronwallBound_of_norm_deriv_right_le hc hdf h₀
      (fun s hs ↦ hBound s (hSub (Ico_subset_Icc_self hs))) t ⟨ht₀, le_rfl⟩

/-- Grönwall's inequality based at time zero, with the time factor taken in
absolute value so that the same bound applies to positive and negative times. -/
theorem norm_le_gronwallBound_of_deriv_le_symmetric {f df : ℝ → E} {r δ K ε t : ℝ}
    (hf : ∀ s ∈ Ioo (-r) r, HasDerivAt f (df s) s)
    (h₀ : ‖f 0‖ ≤ δ) (hBound : ∀ s ∈ Ioo (-r) r, ‖df s‖ ≤ K * ‖f s‖ + ε)
    (ht : t ∈ Ioo (-r) r) :
    ‖f t‖ ≤ gronwallBound δ K ε |t| := by
  by_cases ht₀ : 0 ≤ t
  · rw [abs_of_nonneg ht₀]
    exact norm_le_gronwallBound_of_deriv_le_nonnegative hf h₀ hBound ht ht₀
  have hNeg (s : ℝ) (hs : s ∈ Ioo (-r) r) : -s ∈ Ioo (-r) r :=
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hRev (s : ℝ) (hs : s ∈ Ioo (-r) r) :
      HasDerivAt (fun u ↦ f (-u)) (-df (-s)) s := by
    simpa only [Function.comp_def, neg_one_smul] using
      (hf (-s) (hNeg s hs)).scomp s (hasDerivAt_neg s)
  rw [abs_of_neg (lt_of_not_ge ht₀)]
  have h := norm_le_gronwallBound_of_deriv_le_nonnegative hRev
    (by simpa only [neg_zero] using h₀)
    (fun s hs ↦ by simpa only [norm_neg] using hBound (-s) (hNeg s hs))
    (hNeg t ht) (by linarith)
  simpa only [neg_neg] using h

end TimeEstimate

private theorem gronwallBound_scale_forcing (K c t : ℝ) :
    gronwallBound 0 K c t = c * gronwallBound 0 K 1 t := by
  by_cases hK : K = 0
  · simp [gronwallBound, hK]
  · simp [gronwallBound, hK, div_eq_mul_inv]
    ring

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
variable [IsScalarTower ℝ 𝕜 E]

/-- The variational equation is the derivative of the time map, once the
vector field has a uniform first-order remainder along the compared paths. -/
theorem hasFDerivAt_timeMap_of_variation
    {v : E → E} {φ : E × ℝ → E} {x : E} {S : Set E} {r t K : ℝ}
    {A W : ℝ → E →L[𝕜] E}
    (hS : S ∈ 𝓝 x)
    (hFlow : ∀ y ∈ S, φ (y, 0) = y ∧
      ∀ s ∈ Ioo (-r) r, HasDerivAt (fun u ↦ φ (y, u)) (v (φ (y, s))) s)
    (hW₀ : W 0 = ContinuousLinearMap.id 𝕜 E)
    (hW : ∀ s ∈ Ioo (-r) r, HasDerivAt W ((A s).comp (W s)) s)
    (hA : ∀ s ∈ Ioo (-r) r, ‖A s‖ ≤ K)
    (hRemainder : ∀ c > (0 : ℝ), ∀ᶠ y in 𝓝 x, ∀ s ∈ Ioo (-r) r,
      ‖v (φ (y, s)) - v (φ (x, s)) - A s (φ (y, s) - φ (x, s))‖ ≤ c * ‖y - x‖)
    (ht : t ∈ Ioo (-r) r) :
    HasFDerivAt (fun y ↦ φ (y, t)) (W t) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let M := max (gronwallBound 0 K 1 |t|) 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  let η := c / M
  have hη : 0 < η := div_pos hc hM
  filter_upwards [hS, hRemainder η hη] with y hy hyR
  have hx : x ∈ S := mem_of_mem_nhds hS
  let e (s : ℝ) := φ (y, s) - φ (x, s) - W s (y - x)
  let de (s : ℝ) := v (φ (y, s)) - v (φ (x, s)) - A s (W s (y - x))
  have he₀ : e 0 = 0 := by simp [e, (hFlow y hy).1, (hFlow x hx).1, hW₀]
  have he (s : ℝ) (hs : s ∈ Ioo (-r) r) : HasDerivAt e (de s) s := by
    exact (((hFlow y hy).2 s hs).sub ((hFlow x hx).2 s hs)).sub
      (hasDerivAt_linearVariation_apply (hW s hs) (y - x))
  have hBound (s : ℝ) (hs : s ∈ Ioo (-r) r) : ‖de s‖ ≤ K * ‖e s‖ + η * ‖y - x‖ := by
    have heq : de s = A s (e s) +
        (v (φ (y, s)) - v (φ (x, s)) - A s (φ (y, s) - φ (x, s))) := by
      simp only [e, de, map_sub]
      abel
    rw [heq]
    exact (norm_add_le _ _).trans
      (add_le_add (ContinuousLinearMap.le_of_opNorm_le _ (hA s hs) _) (hyR s hs))
  have hG := norm_le_gronwallBound_of_deriv_le_symmetric he (by rw [he₀, norm_zero]) hBound ht
  have hCoeff : η * gronwallBound 0 K 1 |t| ≤ c := calc
    _ ≤ η * M := mul_le_mul_of_nonneg_left (le_max_left _ _) hη.le
    _ = c := div_mul_cancel₀ _ hM.ne'
  change ‖e t‖ ≤ c * ‖y - x‖
  calc
    ‖e t‖ ≤ gronwallBound 0 K (η * ‖y - x‖) |t| := hG
    _ = (η * gronwallBound 0 K 1 |t|) * ‖y - x‖ := by
      rw [gronwallBound_scale_forcing]
      ring
    _ ≤ c * ‖y - x‖ := mul_le_mul_of_nonneg_right hCoeff (norm_nonneg _)

end QtSelection.Geometry.HamiltonianFlow
