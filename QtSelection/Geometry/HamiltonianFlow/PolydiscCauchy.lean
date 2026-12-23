import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.TorusIntegral

/-!
# The Cauchy integral formula on a finite product of discs
-/

open Complex Set Metric MeasureTheory
open scoped Real

namespace QtSelection.Geometry.HamiltonianFlow

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Each coordinate of the torus parametrization is on its given circle. -/
theorem torusMap_const_mem_sphere {n : ℕ} (c : Fin n → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (θ : Fin n → ℝ) (i : Fin n) :
    torusMap c (fun _ ↦ r) θ i ∈ sphere (c i) r :=
  circleMap_mem_sphere (c i) hr (θ i)

/-- The torus with equal radii is contained in the corresponding closed ball
for the supremum norm on coordinate vectors. -/
theorem torusMap_const_mem_closedBall {n : ℕ} (c : Fin n → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (θ : Fin n → ℝ) : torusMap c (fun _ ↦ r) θ ∈ closedBall c r := by
  rw [mem_closedBall, dist_pi_le_iff hr]
  exact fun i ↦ (torusMap_const_mem_sphere c hr θ i).le

theorem continuous_torusMap_const {n : ℕ} (c : Fin n → ℂ) (r : ℝ) :
    Continuous (torusMap c (fun _ ↦ r)) := by
  unfold torusMap
  fun_prop

omit [CompleteSpace F] in
private theorem cauchyKernel_torusIntegrable {n : ℕ} {f : (Fin n → ℂ) → F}
    {c z : Fin n → ℂ} {r : ℝ} (hr : 0 ≤ r) (hz : z ∈ ball c r)
    (hf : ContinuousOn f (closedBall c r)) :
    TorusIntegrable (fun w ↦ (∏ i, (w i - z i)⁻¹) • f w) c (fun _ ↦ r) := by
  have hφ : Continuous (torusMap c (fun _ ↦ r)) := continuous_torusMap_const c r
  have hF : Continuous (f ∘ torusMap c (fun _ ↦ r)) := by
    rw [← continuousOn_univ]
    exact hf.comp hφ.continuousOn (fun θ _ ↦ torusMap_const_mem_closedBall c hr θ)
  have hDenom (i : Fin n) : Continuous
      (fun θ : Fin n → ℝ ↦ (torusMap c (fun _ ↦ r) θ i - z i)⁻¹) := by
    apply Continuous.inv₀
    · exact ((continuous_apply i).comp hφ).sub continuous_const
    · intro θ he
      have hEdge := torusMap_const_mem_sphere c hr θ i
      have hInner := (dist_le_pi_dist z c i).trans_lt hz
      have hEq : torusMap c (fun _ ↦ r) θ i = z i := sub_eq_zero.mp he
      rw [hEq] at hEdge
      exact ((lt_self_iff_false r).mp (hEdge.symm.trans_lt hInner))
  have hK : Continuous (fun θ : Fin n → ℝ ↦ ∏ i, (torusMap c (fun _ ↦ r) θ i - z i)⁻¹) :=
    continuous_finsetProd _ fun i _ ↦ hDenom i
  exact (hK.smul hF).integrableOn_Icc

private theorem differentiable_cons_head {n : ℕ} (u : Fin n → ℂ) :
    Differentiable ℂ (fun a : ℂ ↦ (Fin.cons a u : Fin (n + 1) → ℂ)) := by
  exact (Fin.consEquivL ℂ (fun _ : Fin (n + 1) ↦ ℂ)).differentiable.comp
    (differentiable_id.prodMk (differentiable_const u))

private theorem differentiable_cons_tail {n : ℕ} (a : ℂ) :
    Differentiable ℂ (fun u : Fin n → ℂ ↦ (Fin.cons a u : Fin (n + 1) → ℂ)) := by
  exact (Fin.consEquivL ℂ (fun _ : Fin (n + 1) ↦ ℂ)).differentiable.comp
    ((differentiable_const a).prodMk differentiable_id)

private theorem cons_mem_closedBall {n : ℕ} {c : Fin (n + 1) → ℂ} {r : ℝ}
    (hr : 0 ≤ r) {a : ℂ} {u : Fin n → ℂ}
    (ha : a ∈ closedBall (c 0) r) (hu : u ∈ closedBall (c ∘ Fin.succ) r) :
    Fin.cons a u ∈ closedBall c r := by
  rw [mem_closedBall, dist_pi_le_iff hr]
  intro i
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · simpa only [Fin.cons_zero] using mem_closedBall.mp ha
  · simpa only [Fin.cons_succ, Function.comp_apply] using
      (dist_le_pi_dist u (c ∘ Fin.succ) k).trans hu

/-- The Cauchy integral formula for a finite product of complex discs of
equal radius, with the Jacobian supplied by Mathlib's torus integral. -/
theorem torusIntegral_cauchyKernel {n : ℕ} {f : (Fin n → ℂ) → F} {c z : Fin n → ℂ} {r : ℝ}
    (hr : 0 < r) (hz : z ∈ ball c r) (hf : DifferentiableOn ℂ f (closedBall c r)) :
    torusIntegral (fun w ↦ (∏ i, (w i - z i)⁻¹) • f w) c (fun _ ↦ r) =
      ((2 * π * I : ℂ) ^ n) • f z := by
  induction n with
  | zero =>
    rw [torusIntegral_dim0, pow_zero, one_smul]
    simp only [Fin.prod_univ_zero, one_smul, Subsingleton.elim c z]
  | succ n ih =>
    let q : ℂ := 2 * π * I
    let c' := c ∘ Fin.succ
    let z' := z ∘ Fin.succ
    have hz0 : z 0 ∈ ball (c 0) r := (dist_le_pi_dist z c 0).trans_lt hz
    have hz' : z' ∈ ball c' r := by
      rw [ball_pi _ hr]
      exact fun i _ ↦ (dist_le_pi_dist z c i.succ).trans_lt hz
    have hInt := cauchyKernel_torusIntegrable hr.le hz hf.continuousOn
    rw [torusIntegral_succ hInt]
    have hCircle : EqOn
        (fun a ↦ torusIntegral (fun w ↦ (∏ i, (Fin.cons a w i - z i)⁻¹) • f (Fin.cons a w))
          c' (fun _ ↦ r))
        (fun a ↦ q ^ n • ((a - z 0)⁻¹ • f (Fin.cons a z'))) (sphere (c 0) r) := by
      intro a ha
      have hf' : DifferentiableOn ℂ (fun w ↦ f (Fin.cons a w)) (closedBall c' r) :=
        hf.comp (differentiable_cons_tail a).differentiableOn
          (fun _ hw ↦ cons_mem_closedBall hr.le (mem_closedBall.mpr ha.le) hw)
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← smul_smul]
      rw [torusIntegral_smul]
      exact congrArg ((a - z 0)⁻¹ • ·) (ih hz' hf') |>.trans (smul_comm _ _ _)
    rw [show (fun _ : Fin (n + 1) ↦ r) ∘ Fin.succ = (fun _ : Fin n ↦ r) from rfl]
    change circleIntegral _ (c 0) r = _
    rw [circleIntegral.integral_congr hr.le hCircle, circleIntegral.integral_smul]
    have hf0 : DifferentiableOn ℂ (fun a ↦ f (Fin.cons a z')) (closedBall (c 0) r) :=
      hf.comp (differentiable_cons_head z').differentiableOn
        (fun _ h ↦ cons_mem_closedBall hr.le h (ball_subset_closedBall hz'))
    rw [hf0.circleIntegral_sub_inv_smul hz0, smul_smul, pow_succ]
    congr
    exact Fin.cons_self_tail z

end QtSelection.Geometry.HamiltonianFlow
