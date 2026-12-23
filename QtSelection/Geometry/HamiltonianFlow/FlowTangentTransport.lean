import QtSelection.Geometry.HamiltonianFlow.DifferentiableFlow
import QtSelection.Geometry.HamiltonianFlow.EquationMultiplier
import QtSelection.Geometry.HamiltonianFlow.SmoothnessTransportTangent

/-!
# Actual transport of equation tangents by the same local flow
-/

open Filter Metric Set
open scoped Topology

namespace QtSelection.Geometry.HamiltonianFlow

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [ProperSpace E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace E] in
/-- Complex differentiable inverse time maps of the same flow identify the
linearized kernels at any sufficiently small time, when the field preserves
the equations through a locally continuous coefficient family. -/
theorem exists_tangentKernelEquiv_along_localFlow
    {v : E → E} {φ : E × ℝ → E} {x₀ : E} {g : E → F}
    {Dg : E → E →L[ℂ] F} {A : E → F →L[ℂ] F} {r : ℝ} {U : Set E}
    (hr : 0 < r) (hCont : ContinuousOn φ (ball x₀ r ×ˢ Ioo (-r) r))
    (hReg : ∀ t ∈ Ioo (-r) r, ContDiffOn ℂ 1 (fun x ↦ φ (x, t)) (ball x₀ r))
    (hFlow : ∀ x ∈ ball x₀ r, φ (x, 0) = x ∧ ∀ t ∈ Ioo (-r) r,
      HasDerivAt (fun s ↦ φ (x, s)) (v (φ (x, t))) t ∧ φ (φ (x, t), -t) = x)
    (hU : U ∈ 𝓝 x₀) (hA : ContinuousOn A U)
    (hg : ∀ᶠ x in 𝓝 x₀, HasFDerivAt g (Dg x) x ∧ Dg x (v x) = A x (g x))
    (hZero : g x₀ = 0) :
    ∃ ε > (0 : ℝ), ∀ t ∈ Ioo (-ε) ε,
      Nonempty ((Dg x₀).toLinearMap.ker ≃ₗ[ℂ] (Dg (φ (x₀, t))).toLinearMap.ker) := by
  obtain ⟨d, hd, hdr, M, hM, hMCont⟩ := exists_equationMultiplier hr hCont
    (fun x hx ↦ ⟨(hFlow x hx).1, fun t ht ↦ ((hFlow x hx).2 t ht).1⟩) hU hA hg
  have hxR : x₀ ∈ ball x₀ r := mem_ball_self hr
  have hxD : x₀ ∈ ball x₀ d := mem_ball_self hd
  have hInit := (hFlow x₀ hxR).1
  have h₀ : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hCon : ContinuousAt (fun t ↦ φ (x₀, t)) 0 :=
    ((hFlow x₀ hxR).2 0 h₀).1.continuousAt
  have hPoint : ∀ᶠ z in 𝓝 x₀, z ∈ ball x₀ d ∧ HasFDerivAt g (Dg z) z :=
    (show ∀ᶠ z in 𝓝 x₀, z ∈ ball x₀ d from ball_mem_nhds _ hd).and
      (hg.mono fun _ hz ↦ hz.1)
  have hPath : ∀ᶠ t : ℝ in 𝓝 0, φ (x₀, t) ∈ ball x₀ d ∧
      HasFDerivAt g (Dg (φ (x₀, t))) (φ (x₀, t)) := by
    have hPoint' : ∀ᶠ z in 𝓝 (φ (x₀, 0)), z ∈ ball x₀ d ∧ HasFDerivAt g (Dg z) z := by
      rwa [hInit]
    exact hCon.eventually hPoint'
  have hTime : ∀ᶠ t : ℝ in 𝓝 0, t ∈ Ioo (-d) d := Ioo_mem_nhds (by linarith) hd
  obtain ⟨ε, hε, hSmall⟩ := Metric.eventually_nhds_iff_ball.mp (hTime.and hPath)
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hSmall
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  let f (z : E) := φ (z, t)
  let b (z : E) := φ (z, -t)
  let y := f x₀
  obtain ⟨htd, hy, hDy⟩ := hSmall t ht
  have hNegD : -t ∈ Ioo (-d) d := ⟨by linarith [htd.2], by linarith [htd.1]⟩
  have hTR : Ioo (-d) d ⊆ Ioo (-r) r := Ioo_subset_Ioo (neg_le_neg hdr.le) hdr.le
  have hBR : ball x₀ d ⊆ ball x₀ r := ball_subset_ball hdr.le
  have hNegR := hTR hNegD
  have htR := hTR htd
  have hF : HasFDerivAt f (fderiv ℂ f x₀) x₀ :=
    ((hReg t htR).contDiffAt (isOpen_ball.mem_nhds hxR)).differentiableAt (by norm_num)
      |>.hasFDerivAt
  have hB : HasFDerivAt b (fderiv ℂ b y) y :=
    ((hReg (-t) hNegR).contDiffAt (isOpen_ball.mem_nhds (hBR hy))).differentiableAt (by norm_num)
      |>.hasFDerivAt
  have hBack : b y = x₀ := ((hFlow x₀ hxR).2 t htR).2
  have hLeft : b ∘ f =ᶠ[𝓝 x₀] id :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hxR) fun z hz ↦ ((hFlow z hz).2 t htR).2
  have hRight : f ∘ b =ᶠ[𝓝 y] id :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds (hBR hy)) fun z hz ↦ by
      change f (b z) = z
      simpa only [f, b, neg_neg] using ((hFlow z hz).2 (-t) hNegR).2
  have hMy : g y = M x₀ t (g x₀) := ((hM x₀ hxD).2 t htd).2
  have hYzero : g y = 0 := by rw [hMy, hZero, map_zero]
  have hEqF : g ∘ f =ᶠ[𝓝 x₀] fun z ↦ M z t (g z) :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hxD) fun z hz ↦ ((hM z hz).2 t htd).2
  have hEqB : g ∘ b =ᶠ[𝓝 y] fun z ↦ M z (-t) (g z) :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hy) fun z hz ↦ ((hM z hz).2 (-t) hNegD).2
  exact ⟨tangentKernelEquivOfEquations rfl hBack hF hB hLeft hRight hg.self_of_nhds.1 hZero
    hDy hYzero ((hMCont t htd).continuousAt (isOpen_ball.mem_nhds hxD))
    ((hMCont (-t) hNegD).continuousAt (isOpen_ball.mem_nhds hy)) hEqF hEqB⟩

/-- Polynomial or holomorphic graph equations and a preserving Hamiltonian
field yield a local flow that transports their tangent kernels. -/
theorem exists_complexFlow_with_tangentKernelEquiv
    {v : E → E} {x₀ : E} {g : E → F} {Dg : E → E →L[ℂ] F} {A : E → F →L[ℂ] F}
    {U : Set E} (hv : ContDiffAt ℂ 1 v x₀) (hU : U ∈ 𝓝 x₀) (hA : ContinuousOn A U)
    (hg : ∀ᶠ x in 𝓝 x₀, HasFDerivAt g (Dg x) x ∧ Dg x (v x) = A x (g x))
    (hZero : g x₀ = 0) :
    ∃ (φ : E × ℝ → E) (r : ℝ), 0 < r ∧
      ContinuousOn φ (ball x₀ r ×ˢ Ioo (-r) r) ∧
      (∀ t ∈ Ioo (-r) r, ContDiffOn ℂ 1 (fun x ↦ φ (x, t)) (ball x₀ r)) ∧
      (∀ x ∈ ball x₀ r, φ (x, 0) = x ∧ ∀ t ∈ Ioo (-r) r,
        HasDerivAt (fun s ↦ φ (x, s)) (v (φ (x, t))) t ∧
        (g (φ (x, t)) = 0 ↔ g x = 0) ∧ φ (φ (x, t), -t) = x) ∧
      (∀ t ∈ Ioo (-r) r,
        Nonempty ((Dg x₀).toLinearMap.ker ≃ₗ[ℂ] (Dg (φ (x₀, t))).toLinearMap.ker)) := by
  obtain ⟨φ, R, hR, hCont, hReg, hFlow⟩ :=
    exists_contDiffOn_timeMaps_preserving_complex_zeroSet hv (hA.continuousAt hU) hg
  obtain ⟨ε, hε, hKernel⟩ := exists_tangentKernelEquiv_along_localFlow hR hCont hReg
    (fun x hx ↦ ⟨(hFlow x hx).1, fun t ht ↦ ⟨((hFlow x hx).2 t ht).1, ((hFlow x hx).2 t ht).2.2⟩⟩)
    hU hA hg hZero
  let r := min R ε
  have hr : 0 < r := lt_min hR hε
  have hBall : ball x₀ r ⊆ ball x₀ R := ball_subset_ball (min_le_left _ _)
  have hTime : Ioo (-r) r ⊆ Ioo (-R) R := Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hTime' : Ioo (-r) r ⊆ Ioo (-ε) ε := Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  exact ⟨φ, r, hr, hCont.mono (Set.prod_mono hBall hTime),
    fun t ht ↦ (hReg t (hTime ht)).mono hBall,
    fun x hx ↦ ⟨(hFlow x (hBall hx)).1, fun t ht ↦ (hFlow x (hBall hx)).2 t (hTime ht)⟩,
    fun t ht ↦ hKernel t (hTime' ht)⟩

end QtSelection.Geometry.HamiltonianFlow
