import QtSelection.Geometry.HamiltonianFlow.InitialVariation

/-!
# Complex differentiable flow maps preserving defining equations
-/

open Filter Metric Set
open scoped Topology

namespace QtSelection.Geometry.HamiltonianFlow

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [ProperSpace E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The same local flow preserving the complex zero set has continuously
complex differentiable time maps on a smaller common product domain. -/
theorem exists_contDiffOn_timeMaps_preserving_complex_zeroSet
    {v : E → E} {x₀ : E} {g : E → F} {Dg : E → E →L[ℂ] F} {A : E → F →L[ℂ] F}
    (hv : ContDiffAt ℂ 1 v x₀) (hA : ContinuousAt A x₀)
    (hg : ∀ᶠ x in 𝓝 x₀, HasFDerivAt g (Dg x) x ∧ Dg x (v x) = A x (g x)) :
    ∃ (φ : E × ℝ → E) (r : ℝ), 0 < r ∧
      ContinuousOn φ (ball x₀ r ×ˢ Ioo (-r) r) ∧
      (∀ t ∈ Ioo (-r) r, ContDiffOn ℂ 1 (fun x ↦ φ (x, t)) (ball x₀ r)) ∧
      (∀ x ∈ ball x₀ r, φ (x, 0) = x ∧ ∀ t ∈ Ioo (-r) r,
        HasDerivAt (fun s ↦ φ (x, s)) (v (φ (x, t))) t ∧
        (g (φ (x, t)) = 0 ↔ g x = 0) ∧ φ (φ (x, t), -t) = x) := by
  obtain ⟨φ, R, hR, hCont, hFlow⟩ := exists_localFlow_preserving_complex_zeroSet hv hA hg
  obtain ⟨r, hr, hrR, hReg⟩ := exists_contDiffOn_timeMaps_of_localFlow hR hv hCont
    (fun x hx ↦ ⟨(hFlow x hx).1, fun t ht ↦ ((hFlow x hx).2 t ht).1⟩)
  have hBall : ball x₀ r ⊆ ball x₀ R := ball_subset_ball hrR.le
  have hTime : Ioo (-r) r ⊆ Ioo (-R) R := Ioo_subset_Ioo (neg_le_neg hrR.le) hrR.le
  refine ⟨φ, r, hr, hCont.mono (Set.prod_mono hBall hTime), hReg, fun x hx ↦ ?_⟩
  exact ⟨(hFlow x (hBall hx)).1, fun t ht ↦ (hFlow x (hBall hx)).2 t (hTime ht)⟩

end QtSelection.Geometry.HamiltonianFlow
