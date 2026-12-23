import QtSelection.Geometry.HamiltonianFlow.ZeroSet

/-!
# Local flows of autonomous fields preserving defining equations
-/

open Filter Metric Set
open scoped NNReal Topology

namespace QtSelection.Geometry.HamiltonianFlow

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
/-- A property holding near a space-time point holds on a small product of
a spatial ball and a symmetric time interval. -/
theorem eventually_prod_ball {x₀ : E} {P : E × ℝ → Prop}
    (h : ∀ᶠ z in 𝓝 (x₀, (0 : ℝ)), P z) :
    ∃ r > (0 : ℝ), ∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (-r) r, P (x, t) := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp h
  rw [← ball_prod_same, Real.ball_eq_Ioo, zero_sub, zero_add] at hsub
  exact ⟨r, hr, fun _ hx _ ht ↦ hsub ⟨hx, ht⟩⟩

/-- The autonomous local flow can be chosen jointly continuous and confined
to any prescribed neighborhood of its base point. -/
theorem exists_localFlow_in [CompleteSpace E] {v : E → E} {x₀ : E} {U : Set E}
    (hv : ContDiffAt ℝ 1 v x₀) (hU : U ∈ 𝓝 x₀) :
    ∃ (φ : E × ℝ → E) (r : ℝ), 0 < r ∧
      ContinuousOn φ (ball x₀ r ×ˢ Ioo (-r) r) ∧
      ∀ x ∈ ball x₀ r, φ (x, 0) = x ∧
        ∀ t ∈ Ioo (-r) r, HasDerivAt (fun s ↦ φ (x, s)) (v (φ (x, t))) t ∧ φ (x, t) ∈ U := by
  obtain ⟨ε, hε, _, r, _, _, hr, hpl⟩ := IsPicardLindelof.of_contDiffAt_one hv
  obtain ⟨φ, hφ, hc⟩ := (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hci : ContinuousOn φ (closedBall x₀ (r : ℝ) ×ˢ Icc (-ε) ε) := by
    simpa only [zero_sub, zero_add] using hc
  have hSol (x : E) (hx : x ∈ closedBall x₀ (r : ℝ)) :
      φ (x, 0) = x ∧ ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt (fun s ↦ φ (x, s)) (v (φ (x, t))) t := by
    refine ⟨(hφ x hx).1, fun t ht ↦ ?_⟩
    have ht' : t ∈ Ioo (0 - ε) (0 + ε) := by simpa only [zero_sub, zero_add] using ht
    exact ((hφ x hx).2 t (Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hAt : ContinuousAt φ (x₀, 0) :=
    hci.continuousAt (prod_mem_nhds_iff.mpr
      ⟨closedBall_mem_nhds x₀ hr', Icc_mem_nhds (by linarith) hε⟩)
  have hCenter : φ (x₀, 0) = x₀ := (hSol x₀ (mem_closedBall_self hr'.le)).1
  have hOut : ∀ᶠ z in 𝓝 (x₀, 0), φ z ∈ U :=
    hAt (hCenter.symm ▸ hU)
  have hIn : ∀ᶠ z in 𝓝 (x₀, 0), z.1 ∈ closedBall x₀ (r : ℝ) ∧ z.2 ∈ Ioo (-ε) ε :=
    prod_mem_nhds_iff.mpr ⟨closedBall_mem_nhds x₀ hr', Ioo_mem_nhds (by linarith) hε⟩
  obtain ⟨d, hd, hSmall⟩ := eventually_prod_ball (hIn.and hOut)
  have h0 : (0 : ℝ) ∈ Ioo (-d) d := ⟨by linarith, hd⟩
  refine ⟨φ, d, hd, hci.mono ?_, fun x hx ↦ ⟨(hSol x (hSmall x hx 0 h0).1.1).1, ?_⟩⟩
  · rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨(hSmall x hx t ht).1.1, Ioo_subset_Icc_self (hSmall x hx t ht).1.2⟩
  · intro t ht
    obtain ⟨⟨hx', ht'⟩, hInU⟩ := hSmall x hx t ht
    exact ⟨(hSol x hx').2 t ht', hInU⟩

private theorem localFlow_neg_time {v : E → E} {φ : E × ℝ → E} {U S : Set E}
    {r t : ℝ} {K : ℝ≥0} (hL : LipschitzOnWith K v U) (hr : 0 < r)
    (hFlow : ∀ x ∈ S, φ (x, 0) = x ∧ ∀ s ∈ Ioo (-r) r,
      HasDerivAt (fun w ↦ φ (x, w)) (v (φ (x, s))) s ∧ φ (x, s) ∈ U)
    {x : E} (hx : x ∈ S) (hy : φ (x, t) ∈ S) (ht : t ∈ Ioo (-(r / 2)) (r / 2)) :
    φ (φ (x, t), -t) = x := by
  let f (s : ℝ) := φ (x, s + t)
  let g (s : ℝ) := φ (φ (x, t), s)
  have h0 : (0 : ℝ) ∈ Ioo (-(r / 2)) (r / 2) := ⟨by linarith, by linarith⟩
  have hNeg : -t ∈ Ioo (-(r / 2)) (r / 2) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hf (s : ℝ) (hs : s ∈ Ioo (-(r / 2)) (r / 2)) :
      HasDerivAt f (v (f s)) s ∧ f s ∈ U := by
    have hst : s + t ∈ Ioo (-r) r := ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
    obtain ⟨hd, hRange⟩ := (hFlow x hx).2 (s + t) hst
    refine ⟨?_, hRange⟩
    have hShift : HasDerivAt (fun w : ℝ ↦ w + t) 1 s := (hasDerivAt_id s).add_const t
    simpa only [one_smul, Function.comp_def] using hd.scomp s hShift
  have hg (s : ℝ) (hs : s ∈ Ioo (-(r / 2)) (r / 2)) :
      HasDerivAt g (v (g s)) s ∧ g s ∈ U :=
    (hFlow (φ (x, t)) hy).2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hInit : f 0 = g 0 := by
    change φ (x, 0 + t) = φ (φ (x, t), 0)
    rw [zero_add, (hFlow _ hy).1]
  have hEq : EqOn f g (Ioo (-(r / 2)) (r / 2)) :=
    ODE_solution_unique_of_mem_Ioo (fun _ _ ↦ hL) h0 hf hg hInit
  calc
    φ (φ (x, t), -t) = f (-t) := (hEq hNeg).symm
    _ = x := by simpa only [f, neg_add_cancel] using (hFlow x hx).1

/-- A continuously differentiable autonomous field whose derivative of the
defining equations is a continuous linear combination of those equations
has a local flow preserving the zero set in both directions. Its inverse on
the local domain is the flow at negative time. -/
theorem exists_localFlow_preserving_zeroSet [CompleteSpace E] {v : E → E} {x₀ : E}
    {g : E → F} {Dg : E → E →L[ℝ] F} {A : E → F →L[ℝ] F}
    (hv : ContDiffAt ℝ 1 v x₀) (hA : ContinuousAt A x₀)
    (hg : ∀ᶠ x in 𝓝 x₀, HasFDerivAt g (Dg x) x ∧ Dg x (v x) = A x (g x)) :
    ∃ (φ : E × ℝ → E) (r : ℝ), 0 < r ∧ ContinuousOn φ (ball x₀ r ×ˢ Ioo (-r) r) ∧
      ∀ x ∈ ball x₀ r, φ (x, 0) = x ∧ ∀ t ∈ Ioo (-r) r,
        HasDerivAt (fun s ↦ φ (x, s)) (v (φ (x, t))) t ∧
        (g (φ (x, t)) = 0 ↔ g x = 0) ∧ φ (φ (x, t), -t) = x := by
  obtain ⟨K, S, hS, hL⟩ := hv.exists_lipschitzOnWith
  let H : ℝ≥0 := ‖A x₀‖₊ + 1
  have hBound : ∀ᶠ x in 𝓝 x₀, ‖A x‖₊ ≤ H :=
    (hA.nnnorm.eventually_lt continuousAt_const (show ‖A x₀‖₊ < H by simp [H])).mono
      fun _ hx ↦ hx.le
  let U := {x ∈ S | (HasFDerivAt g (Dg x) x ∧ Dg x (v x) = A x (g x)) ∧ ‖A x‖₊ ≤ H}
  have hU : U ∈ 𝓝 x₀ := (show ∀ᶠ x in 𝓝 x₀, x ∈ S from hS).and (hg.and hBound)
  obtain ⟨φ, d, hd, hc, hFlow⟩ := exists_localFlow_in hv hU
  have h0 : (0 : ℝ) ∈ Ioo (-d) d := ⟨by linarith, hd⟩
  have hAt : ContinuousAt φ (x₀, 0) :=
    hc.continuousAt (prod_mem_nhds_iff.mpr ⟨ball_mem_nhds x₀ hd, isOpen_Ioo.mem_nhds h0⟩)
  have hCenter : φ (x₀, 0) = x₀ := (hFlow x₀ (mem_ball_self hd)).1
  have hRange : ∀ᶠ z in 𝓝 (x₀, 0), φ z ∈ ball x₀ d :=
    hAt (hCenter.symm ▸ ball_mem_nhds x₀ hd)
  have hDom : ∀ᶠ z in 𝓝 (x₀, 0), z.1 ∈ ball x₀ d ∧ z.2 ∈ Ioo (-(d / 2)) (d / 2) :=
    prod_mem_nhds_iff.mpr ⟨ball_mem_nhds x₀ hd, Ioo_mem_nhds (by linarith) (by linarith)⟩
  obtain ⟨r, hr, hSmall⟩ := eventually_prod_ball (hDom.and hRange)
  have hr0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  let hSub : Ioo (-(d / 2)) (d / 2) ⊆ Ioo (-d) d :=
    fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨φ, r, hr, hc.mono ?_, fun x hx ↦ ⟨(hFlow x (hSmall x hx 0 hr0).1.1).1, ?_⟩⟩
  · rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨(hSmall x hx t ht).1.1, hSub (hSmall x hx t ht).1.2⟩
  · intro t ht
    obtain ⟨⟨hx', ht'⟩, hy'⟩ := hSmall x hx t ht
    obtain ⟨hInit, hCurve⟩ := hFlow x hx'
    refine ⟨(hCurve t (hSub ht')).1, ?_, ?_⟩
    · have hIntegral : IsIntegralCurveOn (fun s ↦ φ (x, s)) (fun _ ↦ v) (Ioo (-d) d) :=
        fun s hs ↦ (hCurve s hs).1.hasDerivWithinAt
      have hMaps : MapsTo (fun s ↦ φ (x, s)) (Ioo (-d) d) U := fun s hs ↦ (hCurve s hs).2
      have hEq (s : ℝ) (hs : s ∈ Ioo (-d) d) (hz : g (φ (x, s)) = 0) :
          EqOn (fun u ↦ g (φ (x, u))) (fun _ ↦ 0) (Ioo (-d) d) :=
        eqOn_zero_of_integralCurveOn (Dg := Dg) (A := A) hIntegral hMaps
          (fun _ hz ↦ hz.2.1) (fun _ hz ↦ hz.2.2) hs hz
      constructor
      · intro hz
        have h := hEq t (hSub ht') hz h0
        simpa only [hInit] using h
      · intro hz
        exact hEq 0 h0 (by simpa only [hInit] using hz) (hSub ht')
    · exact localFlow_neg_time (hL.mono (fun _ hz ↦ hz.1)) hd hFlow hx' hy' ht'

end QtSelection.Geometry.HamiltonianFlow
