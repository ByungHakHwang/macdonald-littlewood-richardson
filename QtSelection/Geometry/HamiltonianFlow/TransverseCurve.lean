import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Leaving a curve in a transverse direction
-/

open Filter Set
open scoped Topology

namespace QtSelection.Geometry.HamiltonianFlow

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If the velocity has a nonzero component under the derivative of a
local defining map of a smooth slice, the trajectory leaves that slice.
This applies to a one-dimensional embedded curve in local coordinates. -/
theorem eventually_notMem_of_transverse_levelSet {γ : ℝ → E} {t₀ : ℝ} {v : E}
    {C : Set E} {q : E → F} {Dq : E →L[ℝ] F}
    (hγ : HasDerivAt γ v t₀) (hq : HasFDerivAt q Dq (γ t₀)) (hv : Dq v ≠ 0)
    (hC : ∀ᶠ z in 𝓝 (γ t₀), z ∈ C → q z = q (γ t₀)) :
    ∀ᶠ t in 𝓝[≠] t₀, γ t ∉ C := by
  have hDerivative : HasDerivAt (q ∘ γ) (Dq v) t₀ := hq.comp_hasDerivAt t₀ hγ
  have hAvoid := hDerivative.eventually_ne (c := q (γ t₀)) hv
  filter_upwards [hAvoid, (hγ.continuousAt.eventually hC).filter_mono nhdsWithin_le_nhds] with
    t hNe hEq
  exact fun hMem ↦ hNe (hEq hMem)

/-- A regular curve whose parameter can be recovered by a differentiable
coordinate cannot contain a trajectory transverse to the image of its
parameter derivative. The parameter space may be the real or complex line. -/
theorem eventually_notMem_of_transverse_parametricCurve {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {γ : ℝ → E} {t₀ : ℝ} {v : E} {C : Set E}
    {curve : P → E} {coord : E → P} {Dc : P →L[ℝ] E} {Dp : E →L[ℝ] P}
    (hγ : HasDerivAt γ v t₀) (hAt : γ t₀ ∈ C)
    (hCurve : HasFDerivAt curve Dc (coord (γ t₀)))
    (hCoord : HasFDerivAt coord Dp (γ t₀)) (hv : v ∉ LinearMap.range Dc.toLinearMap)
    (hParam : ∀ᶠ z in 𝓝 (γ t₀), z ∈ C → curve (coord z) = z) :
    ∀ᶠ t in 𝓝[≠] t₀, γ t ∉ C := by
  let q (z : E) := z - curve (coord z)
  let Dq := ContinuousLinearMap.id ℝ E - Dc.comp Dp
  have hq : HasFDerivAt q Dq (γ t₀) :=
    (hasFDerivAt_id (γ t₀)).sub (hCurve.comp (γ t₀) hCoord)
  have hNonzero : Dq v ≠ 0 := by
    change v - Dc (Dp v) ≠ 0
    exact sub_ne_zero.mpr fun he ↦ hv ⟨Dp v, he.symm⟩
  apply eventually_notMem_of_transverse_levelSet hγ hq hNonzero
  filter_upwards [hParam] with z hz hzC
  simp only [q, hz hzC, hParam.self_of_nhds hAt, sub_self]

end QtSelection.Geometry.HamiltonianFlow
