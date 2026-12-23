import QtSelection.Geometry.HamiltonianFlow.LinearVariationStability
import QtSelection.Geometry.HamiltonianFlow.LocalFlow

/-!
# Evolution of defining equations along a fixed local flow
-/

open Filter Metric Set
open scoped NNReal Topology

namespace QtSelection.Geometry.HamiltonianFlow

variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
  [IsScalarTower ℝ 𝕜 E] [ProperSpace E]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  [IsScalarTower ℝ 𝕜 F] [CompleteSpace F]

/-- Along a given local flow, a system of equations whose derivatives in
the direction of the field are linear combinations of the equations evolves
by continuous linear operators. On a smaller product neighborhood, the
operators have identity initial values and are continuous in the starting
point at each fixed time. -/
theorem exists_equationMultiplier {v : E → E} {φ : E × ℝ → E} {x₀ : E} {r : ℝ}
    (hr : 0 < r) (hCont : ContinuousOn φ (ball x₀ r ×ˢ Ioo (-r) r))
    (hFlow : ∀ x ∈ ball x₀ r, φ (x, 0) = x ∧
      ∀ t ∈ Ioo (-r) r, HasDerivAt (fun s ↦ φ (x, s)) (v (φ (x, t))) t)
    {g : E → F} {Dg : E → E →L[𝕜] F} {A : E → F →L[𝕜] F} {U : Set E}
    (hU : U ∈ 𝓝 x₀) (hA : ContinuousOn A U)
    (hg : ∀ᶠ x in 𝓝 x₀, HasFDerivAt g (Dg x) x ∧ Dg x (v x) = A x (g x)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r ∧
      ∃ M : E → ℝ → F →L[𝕜] F,
        (∀ x ∈ ball x₀ ε, M x 0 = ContinuousLinearMap.id 𝕜 F ∧
          ∀ t ∈ Ioo (-ε) ε,
            HasDerivAt (M x) ((A (φ (x, t))).comp (M x t)) t ∧
              g (φ (x, t)) = M x t (g x)) ∧
        ∀ t ∈ Ioo (-ε) ε, ContinuousOn (fun x ↦ M x t) (ball x₀ ε) := by
  classical
  let K := ‖A x₀‖ + 1
  have hK : 0 ≤ K := by positivity
  have hBound : ∀ᶠ z in 𝓝 x₀, ‖A z‖ ≤ K :=
    ((hA.continuousAt hU).norm.eventually_lt continuousAt_const
      (lt_add_of_pos_right _ zero_lt_one)).mono fun _ hz ↦ hz.le
  have hCenter : φ (x₀, 0) = x₀ := (hFlow x₀ (mem_ball_self hr)).1
  have hAt : ContinuousAt φ (x₀, 0) :=
    hCont.continuousAt (prod_mem_nhds_iff.mpr
      ⟨ball_mem_nhds x₀ hr, Ioo_mem_nhds (neg_lt_zero.mpr hr) hr⟩)
  have hGood : ∀ᶠ z in 𝓝 (φ (x₀, 0)),
      z ∈ U ∧ (HasFDerivAt g (Dg z) z ∧ Dg z (v z) = A z (g z)) ∧ ‖A z‖ ≤ K := by
    rw [hCenter]
    exact (show ∀ᶠ z in 𝓝 x₀, z ∈ U from hU).and (hg.and hBound)
  obtain ⟨d, hd, hSmall⟩ := eventually_prod_ball (hAt.eventually hGood)
  let δ := min (r / 2) (d / 2)
  have hδ : 0 < δ := lt_min (half_pos hr) (half_pos hd)
  have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hδd : δ < d := (min_le_right _ _).trans_lt (half_lt_self hd)
  let S := closedBall x₀ δ
  let J := Icc (-δ) δ
  let D (x : E) (t : ℝ) := A (φ (x, t))
  have hSr : S ⊆ ball x₀ r := closedBall_subset_ball hδr
  have hJr : J ⊆ Ioo (-r) r := Icc_subset_Ioo (neg_lt_neg hδr) hδr
  have hAll (x : E) (hx : x ∈ S) (t : ℝ) (ht : t ∈ J) :
      φ (x, t) ∈ U ∧
        (HasFDerivAt g (Dg (φ (x, t))) (φ (x, t)) ∧
          Dg (φ (x, t)) (v (φ (x, t))) = D x t (g (φ (x, t)))) ∧ ‖D x t‖ ≤ K :=
    hSmall x (closedBall_subset_ball hδd hx) t (Icc_subset_Ioo (neg_lt_neg hδd) hδd ht)
  have hCoef : ContinuousOn (Function.uncurry D) (S ×ˢ J) :=
    hA.comp (hCont.mono (Set.prod_mono hSr hJr))
      (fun p hp ↦ (hAll p.1 hp.1 p.2 hp.2).1)
  have hContD (x : E) (hx : x ∈ S) : ContinuousOn (D x) J :=
    hCoef.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht ↦ ⟨hx, ht⟩)
  obtain ⟨ε, hε, hεδ, hVar⟩ := exists_linearVariation (𝕜 := 𝕜) (E := F) hδ hK
  have hεr : ε < r := hεδ.trans_lt hδr
  have hClosed : Icc (-ε) ε ⊆ J := Icc_subset_Icc (neg_le_neg hεδ) hεδ
  have hOpen : Ioo (-ε) ε ⊆ J := fun _ ht ↦ hClosed (Ioo_subset_Icc_self ht)
  have hBall : ball x₀ ε ⊆ S := (ball_subset_closedBall).trans (closedBall_subset_closedBall hεδ)
  choose W hW₀ hW using fun (x : E) (hx : x ∈ S) ↦
    hVar (D x) (hContD x hx) (fun t ht ↦ (hAll x hx t ht).2.2)
  let M (x : E) : ℝ → F →L[𝕜] F := if hx : x ∈ S then W x hx else 0
  have hM₀ (x : E) (hx : x ∈ S) : M x 0 = ContinuousLinearMap.id 𝕜 F := by
    simpa only [M, dite_eq_left hx] using hW₀ x hx
  have hM (x : E) (hx : x ∈ S) (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :
      HasDerivAt (M x) ((D x t).comp (M x t)) t := by
    simpa only [M, dite_eq_left hx] using hW x hx t ht
  have hCoefUniform : UniformContinuousOn (Function.uncurry D) (S ×ˢ Icc (-ε) ε) :=
    ((isCompact_closedBall x₀ δ).prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hCoef.mono (Set.prod_mono subset_rfl hClosed))
  refine ⟨ε, hε, hεr, M, ?_, ?_⟩
  · intro x hx
    have hxS := hBall hx
    have hFlowX := hFlow x (hSr hxS)
    have hZero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
    have hLeft (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :
        HasDerivAt (fun s ↦ g (φ (x, s))) (D x t (g (φ (x, t)))) t := by
      obtain ⟨_, ⟨hDg, hEq⟩, _⟩ := hAll x hxS t (hOpen ht)
      rw [← hEq]
      exact (hDg.restrictScalars ℝ).comp_hasDerivAt t (hFlowX.2 t (hJr (hOpen ht)))
    let K' : ℝ≥0 := ⟨K, hK⟩
    have hEq : EqOn (fun s ↦ g (φ (x, s))) (fun s ↦ M x s (g x)) (Ioo (-ε) ε) := by
      apply ODE_solution_unique_of_mem_Ioo (v := fun s y ↦ D x s y)
        (s := fun _ ↦ univ) (K := K')
      · intro t ht
        exact ((D x t).lipschitzWith.weaken ((hAll x hxS t (hOpen ht)).2.2)).lipschitzOnWith
      · exact hZero
      · exact fun t ht ↦ ⟨hLeft t ht, mem_univ _⟩
      · exact fun t ht ↦ ⟨hasDerivAt_linearVariation_apply (hM x hxS t ht) (g x), mem_univ _⟩
      · rw [hFlowX.1, hM₀ x hxS]
        rfl
    exact ⟨hM₀ x hxS, fun t ht ↦ ⟨hM x hxS t ht, hEq ht⟩⟩
  · intro t ht
    exact (uniformContinuousOn_linearVariation hK hCoefUniform
      (fun x hx s hs ↦ (hAll x hx s (hOpen hs)).2.2) hM₀ hM ht).continuousOn.mono hBall

end QtSelection.Geometry.HamiltonianFlow
