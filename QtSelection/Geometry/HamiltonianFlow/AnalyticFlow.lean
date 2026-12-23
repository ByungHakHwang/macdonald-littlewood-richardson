import QtSelection.Geometry.HamiltonianFlow.FlowTangentTransport
import QtSelection.Geometry.HamiltonianFlow.PolydiscAnalyticity

/-!
# Biholomorphic local flow maps preserving defining equations
-/

open Filter Metric Set
open scoped Topology

namespace QtSelection.Geometry.HamiltonianFlow

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The time maps transporting the tangent kernels of the defining equations
are analytic on a common open domain. -/
theorem exists_analyticComplexFlow_with_tangentKernelEquiv [CompleteSpace F]
    {v : E → E} {x₀ : E} {g : E → F} {Dg : E → E →L[ℂ] F} {A : E → F →L[ℂ] F}
    {U : Set E} (hv : ContDiffAt ℂ 1 v x₀) (hU : U ∈ 𝓝 x₀) (hA : ContinuousOn A U)
    (hg : ∀ᶠ x in 𝓝 x₀, HasFDerivAt g (Dg x) x ∧ Dg x (v x) = A x (g x))
    (hZero : g x₀ = 0) :
    ∃ (φ : E × ℝ → E) (r : ℝ), 0 < r ∧
      ContinuousOn φ (ball x₀ r ×ˢ Ioo (-r) r) ∧
      (∀ t ∈ Ioo (-r) r, AnalyticOnNhd ℂ (fun x ↦ φ (x, t)) (ball x₀ r)) ∧
      (∀ x ∈ ball x₀ r, φ (x, 0) = x ∧ ∀ t ∈ Ioo (-r) r,
        HasDerivAt (fun s ↦ φ (x, s)) (v (φ (x, t))) t ∧
        (g (φ (x, t)) = 0 ↔ g x = 0) ∧ φ (φ (x, t), -t) = x) ∧
      (∀ t ∈ Ioo (-r) r,
        Nonempty ((Dg x₀).toLinearMap.ker ≃ₗ[ℂ] (Dg (φ (x₀, t))).toLinearMap.ker)) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨φ, r, hr, hCont, hReg, hFlow, hTan⟩ :=
    exists_complexFlow_with_tangentKernelEquiv hv hU hA hg hZero
  refine ⟨φ, r, hr, hCont, ?_, hFlow, hTan⟩
  exact fun t ht ↦ analyticOnNhd_of_differentiableOn_finiteDimensional
    isOpen_ball (hReg t ht).differentiableOn_one

end QtSelection.Geometry.HamiltonianFlow
