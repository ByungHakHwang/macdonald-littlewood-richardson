import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Integral recovery along a ray through closed linearity cones

A ray covered by finitely many convex regions has a tail in one region. If
the regions are closed cones and the function is linear on each, its value
on the ray direction is the difference at consecutive tail points.
-/

namespace QtSelection.LR.Hive.Saturation

open Filter Set
open scoped Topology

variable {I E F : Type*} [Finite I] [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

/-- If finitely many convex regions cover all natural-index points on an
affine ray, one region contains a tail of these points. -/
theorem exists_ray_tail_in_convex_cover (D : I → Set E) (hConvex : ∀ i, Convex ℝ (D i))
    (b a : E) (hCover : ∀ k : ℕ, ∃ i, (k : ℝ) • b + a ∈ D i) :
    ∃ (i : I) (k₀ : ℕ), ∀ k : ℕ, k₀ ≤ k → (k : ℝ) • b + a ∈ D i := by
  classical
  choose index hIndex using hCover
  obtain ⟨i, hInf⟩ := Finite.exists_infinite_fiber index
  let S : Set ℕ := index ⁻¹' {i}
  have hInfinite : S.Infinite := Set.infinite_coe_iff.mp hInf
  have hIn (k : ℕ) (hk : k ∈ S) : (k : ℝ) • b + a ∈ D i := by
    have hi : index k = i := hk
    exact hi ▸ hIndex k
  obtain ⟨k₀, hk₀, _⟩ := hInfinite.exists_gt 0
  let f : ℝ →ᵃ[ℝ] E := (LinearMap.toSpanSingleton ℝ E b).toAffineMap + AffineMap.const ℝ ℝ a
  have hLine : Set.OrdConnected (f ⁻¹' D i) := ((hConvex i).affine_preimage f).ordConnected
  refine ⟨i, k₀, fun k hk ↦ ?_⟩
  obtain ⟨j, hj, hjk⟩ := hInfinite.exists_gt k
  have hk₀' : (k₀ : ℝ) ∈ f ⁻¹' D i := hIn k₀ hk₀
  have hj' : (j : ℝ) ∈ f ⁻¹' D i := hIn j hj
  have hk' : (k : ℝ) ∈ Set.Icc (k₀ : ℝ) (j : ℝ) :=
    ⟨by exact_mod_cast hk, by exact_mod_cast hjk.le⟩
  exact hLine.out hk₀' hj' hk'

variable [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- Suppose a function agrees with a linear map on each of finitely many
closed convex cones. If the function's values on the integral parameters of
one ray belong to an additive subgroup, the value in the direction of that
ray also belongs to the subgroup. -/
theorem value_mem_addSubgroup_of_ray (D : I → Set E) (L : I → E →ₗ[ℝ] F)
    (hConvex : ∀ i, Convex ℝ (D i)) (hClosed : ∀ i, IsClosed (D i))
    (hScale : ∀ i x, x ∈ D i → ∀ c : ℝ, 0 ≤ c → c • x ∈ D i)
    (f : E → F) (hLinear : ∀ i x, x ∈ D i → f x = L i x)
    (b a : E) (hCover : ∀ k : ℕ, ∃ i, (k : ℝ) • b + a ∈ D i)
    (G : AddSubgroup F) (hIntegral : ∀ k : ℕ, f ((k : ℝ) • b + a) ∈ G) : f b ∈ G := by
  obtain ⟨i, k₀, hTail⟩ := exists_ray_tail_in_convex_cover D hConvex b a hCover
  have hLimit : Tendsto (fun k : ℕ ↦ b + (1 / ((k : ℝ) + 1)) • a) atTop (𝓝 b) := by
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x := b)).add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul
        (tendsto_const_nhds (x := a)))
  have hAt : b ∈ D i := by
    apply (hClosed i).mem_of_tendsto hLimit
    filter_upwards [eventually_ge_atTop k₀] with k hk
    have hk' : k₀ ≤ k + 1 := hk.trans (Nat.le_succ k)
    have hp : 0 < (k : ℝ) + 1 := by positivity
    have hScale' := hScale i _ (hTail (k + 1) hk') (1 / ((k : ℝ) + 1)) (by positivity)
    simpa only [Nat.cast_add, Nat.cast_one, smul_add, smul_smul, div_mul_cancel₀ _ hp.ne',
      one_smul] using hScale'
  rw [hLinear i b hAt]
  have hRight := hIntegral (k₀ + 1)
  have hLeft := hIntegral k₀
  rw [hLinear i _ (hTail (k₀ + 1) (Nat.le_succ k₀))] at hRight
  rw [hLinear i _ (hTail k₀ le_rfl)] at hLeft
  have hin := G.sub_mem hRight hLeft
  rw [← map_sub] at hin
  have hStep : ((↑(k₀ + 1) : ℝ) • b + a) - ((k₀ : ℝ) • b + a) = b := by
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    abel
  simpa only [hStep] using hin

end QtSelection.LR.Hive.Saturation
