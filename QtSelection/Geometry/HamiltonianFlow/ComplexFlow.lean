import QtSelection.Geometry.HamiltonianFlow.LocalFlow

/-!
# Real-time flows for complex differentiable fields and equations
-/

open Filter Metric Set
open scoped Topology

namespace QtSelection.Geometry.HamiltonianFlow

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- For holomorphic defining equations and a continuously complex-differentiable
field, the real-time local flow preserves the complex zero set in both
directions. The inverse is the real-time flow at the opposite time. -/
theorem exists_localFlow_preserving_complex_zeroSet {v : E → E} {x₀ : E}
    {g : E → F} {Dg : E → E →L[ℂ] F} {A : E → F →L[ℂ] F}
    (hv : ContDiffAt ℂ 1 v x₀) (hA : ContinuousAt A x₀)
    (hg : ∀ᶠ x in 𝓝 x₀, HasFDerivAt g (Dg x) x ∧ Dg x (v x) = A x (g x)) :
    ∃ (φ : E × ℝ → E) (r : ℝ), 0 < r ∧ ContinuousOn φ (ball x₀ r ×ˢ Ioo (-r) r) ∧
      ∀ x ∈ ball x₀ r, φ (x, 0) = x ∧ ∀ t ∈ Ioo (-r) r,
        HasDerivAt (fun s ↦ φ (x, s)) (v (φ (x, t))) t ∧
        (g (φ (x, t)) = 0 ↔ g x = 0) ∧ φ (φ (x, t), -t) = x := by
  let restrict := ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ
  exact exists_localFlow_preserving_zeroSet (Dg := fun x ↦ (Dg x).restrictScalars ℝ)
    (A := restrict ∘ A) (hv.restrict_scalars ℝ) (restrict.continuous.continuousAt.comp hA)
    (hg.mono fun _ hx ↦ ⟨hx.1.restrictScalars ℝ, hx.2⟩)

end QtSelection.Geometry.HamiltonianFlow
