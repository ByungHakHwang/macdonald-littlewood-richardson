import QtSelection.Geometry.HamiltonianFlow.PolydiscCauchy
import Mathlib.Topology.ContinuousMap.Units

/-!
# Complex differentiability implies analyticity in finite dimension

The torus Cauchy kernel is analytic with values in a Banach algebra of
continuous functions. Weighted integration turns this kernel into the
original map near the center of the polydisc.
-/

open Complex Set Metric MeasureTheory Filter
open scoped Real Topology

namespace QtSelection.Geometry.HamiltonianFlow

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private noncomputable def weightedIntegral {A : Type*} [TopologicalSpace A] [T2Space A]
    [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) [IsFiniteMeasure μ] (h : C(A, F)) : C(A, ℂ) →L[ℂ] F := by
  have hInt (g : C(A, ℂ)) : Integrable (fun θ ↦ g θ • h θ) μ := by
    rw [← integrableOn_univ]
    exact (g.continuous.smul h.continuous).continuousOn.integrableOn_compact isCompact_univ
  refine LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ θ, g θ • h θ ∂μ
      map_add' := ?_
      map_smul' := ?_ }
    (‖h‖ * μ.real univ) ?_
  · intro g k
    simp only [ContinuousMap.add_apply, add_smul]
    exact integral_add (hInt g) (hInt k)
  · intro a g
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, integral_smul]
  · intro g
    calc
      ‖∫ θ, g θ • h θ ∂μ‖ ≤ (‖g‖ * ‖h‖) * μ.real univ := by
        apply norm_integral_le_of_norm_le_const
        exact Eventually.of_forall fun θ ↦ by
          rw [norm_smul]
          exact mul_le_mul (g.norm_coe_le_norm θ) (h.norm_coe_le_norm θ)
            (norm_nonneg _) (norm_nonneg _)
      _ = _ := (mul_assoc _ _ _).trans (mul_comm _ _)

private theorem sub_torusMap_ne_zero {n : ℕ} {c z : Fin n → ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hz : z ∈ ball c r) (θ : Fin n → ℝ) (i : Fin n) :
    torusMap c (fun _ ↦ r) θ i - z i ≠ 0 := by
  intro he
  have hEdge := torusMap_const_mem_sphere c hr θ i
  have hInner := (dist_le_pi_dist z c i).trans_lt hz
  rw [sub_eq_zero.mp he] at hEdge
  exact (lt_irrefl r) (hEdge.symm.trans_lt hInner)

/-- Complex differentiability on the closed polydisc yields analyticity at its center. -/
theorem analyticAt_of_differentiableOn_polydisc {n : ℕ} {f : (Fin n → ℂ) → F}
    {c : Fin n → ℂ} {r : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (closedBall c r)) :
    AnalyticAt ℂ f c := by
  let B : Set (Fin n → ℝ) := Icc 0 (fun _ ↦ 2 * π)
  have hB : MeasurableSet B := measurableSet_Icc
  let : CompactSpace B := isCompact_iff_compactSpace.mp isCompact_Icc
  let μ : Measure B := Measure.comap Subtype.val volume
  let : IsFiniteMeasure μ := ⟨by
    rw [show μ = Measure.comap Subtype.val volume from rfl,
      (MeasurableEmbedding.subtype_coe hB).comap_apply, Set.image_univ,
      Subtype.range_coe_subtype]
    exact measure_Icc_lt_top⟩
  let φ := torusMap c (fun _ ↦ r)
  have hφ : Continuous φ := continuous_torusMap_const c r
  have hF : Continuous (f ∘ φ) := by
    rw [← continuousOn_univ]
    exact hf.continuousOn.comp hφ.continuousOn (fun θ _ ↦ torusMap_const_mem_closedBall c hr.le θ)
  let ζ (i : Fin n) : C(B, ℂ) :=
    ⟨fun θ ↦ φ θ.val i, ((continuous_apply i).comp hφ).comp continuous_subtype_val⟩
  let a (i : Fin n) : (Fin n → ℂ) →L[ℂ] C(B, ℂ) :=
    (ContinuousLinearMap.const (R := ℂ) B).comp (ContinuousLinearMap.proj (R := ℂ) i)
  let P (z : Fin n → ℂ) : C(B, ℂ) := ∏ i, Ring.inverse (ζ i - a i z)
  have hUnit {z : Fin n → ℂ} (hz : z ∈ ball c r) (i : Fin n) :
      IsUnit (ζ i - a i z) := by
    apply (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr
    exact fun θ ↦ sub_torusMap_ne_zero hr.le hz θ.val i
  have hP : AnalyticAt ℂ P c := by
    apply Finset.analyticAt_fun_prod
    intro i _
    have ha : AnalyticAt ℂ (fun z ↦ ζ i - a i z) c :=
      analyticAt_const.sub ((a i).analyticAt c)
    exact AnalyticAt.comp (f := fun z ↦ ζ i - a i z)
      (analyticOnNhd_inverse (𝕜 := ℂ) (ζ i - a i c) (hUnit (mem_ball_self hr) i)) ha
  have hPoint {z : Fin n → ℂ} (hz : z ∈ ball c r) (θ : B) :
      P z θ = ∏ i, (φ θ.val i - z i)⁻¹ := by
    simp only [P, ContinuousMap.prod_apply]
    apply Finset.prod_congr rfl
    intro i _
    apply eq_inv_of_mul_eq_one_left
    exact congrArg (fun g : C(B, ℂ) ↦ g θ) (Ring.inverse_mul_cancel _ (hUnit hz i))
  let J (θ : Fin n → ℝ) : ℂ := ∏ i, (r : ℂ) * exp (θ i * I) * I
  have hJ : Continuous J := by dsimp only [J]; fun_prop
  let h : C(B, F) :=
    ⟨fun θ ↦ J θ.val • f (φ θ.val), (hJ.smul hF).comp continuous_subtype_val⟩
  let L := weightedIntegral μ h
  let q : ℂ := (2 * π * I : ℂ) ^ n
  have hq : q ≠ 0 := by simp [q, Real.pi_ne_zero]
  have hAnalytic : AnalyticAt ℂ (fun z ↦ q⁻¹ • L (P z)) c :=
    analyticAt_const.smul ((L.analyticAt (P c)).comp hP)
  apply hAnalytic.congr
  filter_upwards [ball_mem_nhds c hr] with z hz
  have hIntegral : L (P z) =
      torusIntegral (fun w ↦ (∏ i, (w i - z i)⁻¹) • f w) c (fun _ ↦ r) := by
    change (∫ θ : B, P z θ • h θ ∂μ) = _
    unfold torusIntegral
    have he (θ : B) : P z θ • h θ =
        J θ.val • ((∏ i, (φ θ.val i - z i)⁻¹) • f (φ θ.val)) := by
      rw [hPoint hz]
      exact smul_comm _ _ _
    simp_rw [he]
    exact integral_subtype_comap (μ := volume) hB
      (fun θ ↦ J θ • ((∏ i, (φ θ i - z i)⁻¹) • f (φ θ)))
  rw [hIntegral, torusIntegral_cauchyKernel hr hz hf]
  change q⁻¹ • (q • f z) = f z
  rw [smul_smul, inv_mul_cancel₀ hq, one_smul]

/-- On an open subset of a finite-dimensional complex normed space, every
complex differentiable Banach-valued map is analytic. -/
theorem analyticOnNhd_of_differentiableOn_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E → F} {U : Set E} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U := by
  let n := Module.finrank ℂ E
  let e : E ≃L[ℂ] (Fin n → ℂ) :=
    (LinearEquiv.ofFinrankEq E (Fin n → ℂ) (by simp [n])).toContinuousLinearEquiv
  have hOpen : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
  have hg : DifferentiableOn ℂ (f ∘ e.symm) (e.symm ⁻¹' U) :=
    hf.comp e.symm.differentiable.differentiableOn (fun _ ht ↦ ht)
  intro x hx
  have hex : e x ∈ e.symm ⁻¹' U := by simpa only [mem_preimage, e.symm_apply_apply] using hx
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hex)
  have hAt : AnalyticAt ℂ (f ∘ e.symm) (e x) :=
    analyticAt_of_differentiableOn_polydisc (half_pos hr)
      (hg.mono ((closedBall_subset_ball (half_lt_self hr)).trans hsub))
  simpa only [Function.comp_def, e.symm_apply_apply] using hAt.comp (e.toContinuousLinearMap.analyticAt x)

end QtSelection.Geometry.HamiltonianFlow
