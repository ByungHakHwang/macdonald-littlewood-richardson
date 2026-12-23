import QtSelection.LR.Horn.Spectra.SchubertGraphAction
import QtSelection.LR.Horn.Spectra.SchubertIncidenceConfinement

/-!
# Uniqueness of a transverse incidence near a singleton fiber

The image of a small graph under a small block perturbation is again a
small graph. Compactness puts all candidate incident planes in the local
graph chart, where uniqueness follows from the inverse function theorem.
-/

noncomputable section

open Filter
open scoped Topology

namespace QtSelection.LR.Horn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace E]

private def graphImageFirst (P : FlagPerturbation E F) (x : E →L[ℂ] F) : E →L[ℂ] E :=
  1 + P.1 + P.2.1.comp x

private def graphImageSecond (P : FlagPerturbation E F) (x : E →L[ℂ] F) : E →L[ℂ] F :=
  P.2.2.1 + x + P.2.2.2.comp x

private def graphImageSlope (P : FlagPerturbation E F) (x : E →L[ℂ] F) : E →L[ℂ] F :=
  (graphImageSecond P x).comp (Ring.inverse (graphImageFirst P x))

omit [CompleteSpace E] in
private theorem graphImageSlope_residual (P : FlagPerturbation E F) (x : E →L[ℂ] F)
    (hP : IsUnit (graphImageFirst P x)) : flagGraphResidual P x (graphImageSlope P x) = 0 := by
  let y := graphImageSlope P x
  have hEq : y.comp (graphImageFirst P x) = graphImageSecond P x := by
    change ((graphImageSecond P x).comp (Ring.inverse (graphImageFirst P x))).comp _ = _
    rw [ContinuousLinearMap.comp_assoc]
    change (graphImageSecond P x).comp (Ring.inverse (graphImageFirst P x) * graphImageFirst P x) = _
    rw [Ring.inverse_mul_cancel _ hP]
    exact ContinuousLinearMap.comp_id _
  apply ContinuousLinearMap.ext
  intro z
  have hEval := DFunLike.congr_fun hEq z
  change y ((z + P.1 z) + P.2.1 (x z)) = P.2.2.1 z + x z + P.2.2.2 (x z) at hEval
  rw [map_add, map_add] at hEval
  change P.2.2.1 z + (x z - y z) + P.2.2.2 (x z) - y (P.1 z) - y (P.2.1 (x z)) = 0
  calc
    _ = (P.2.2.1 z + x z + P.2.2.2 (x z)) -
          (y z + y (P.1 z) + y (P.2.1 (x z))) := by abel
    _ = 0 := sub_eq_zero.mpr hEval.symm

private theorem eventually_unit_graphImageFirst :
    ∀ᶠ t : FlagPerturbation E F × (E →L[ℂ] F) in 𝓝 (0, 0), IsUnit (graphImageFirst t.1 t.2) := by
  have hC : Continuous (fun t : FlagPerturbation E F × (E →L[ℂ] F) ↦ graphImageFirst t.1 t.2) := by
    unfold graphImageFirst
    fun_prop
  have h0 : graphImageFirst (0 : FlagPerturbation E F) 0 = 1 := by simp [graphImageFirst]
  have hUnit : IsUnit (graphImageFirst (0 : FlagPerturbation E F) 0) := by rw [h0]; exact isUnit_one
  exact hC.continuousAt.eventually (Units.isOpen.mem_nhds hUnit)

private theorem tendsto_graphImageSlope :
    Tendsto (fun t : FlagPerturbation E F × (E →L[ℂ] F) ↦ graphImageSlope t.1 t.2) (𝓝 (0, 0)) (𝓝 0) := by
  let D := FlagPerturbation E F × (E →L[ℂ] F)
  have hA : Continuous (fun t : D ↦ graphImageFirst t.1 t.2) := by
    unfold graphImageFirst
    fun_prop
  have hA₀ : graphImageFirst (0 : FlagPerturbation E F) 0 = 1 := by simp [graphImageFirst]
  have hB : Continuous (fun t : D ↦ graphImageSecond t.1 t.2) := by
    unfold graphImageSecond
    fun_prop
  have hI : ContinuousAt (fun t : D ↦ Ring.inverse (graphImageFirst t.1 t.2)) (0, 0) := by
    let g (t : D) := graphImageFirst t.1 t.2
    have hAt : ContinuousAt Ring.inverse (g (0, 0)) := by
      change ContinuousAt Ring.inverse (graphImageFirst (0 : FlagPerturbation E F) 0)
      rw [hA₀]
      exact NormedRing.inverse_continuousAt (1 : (E →L[ℂ] E)ˣ)
    exact hAt.comp (hA.continuousAt (x := (0, 0)))
  simpa only [graphImageSlope, graphImageSecond, Prod.fst_zero, Prod.snd_zero,
    ContinuousLinearMap.zero_comp, add_zero] using (hB.continuousAt.clm_comp hI).tendsto

variable [CompleteSpace F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

private abbrev FlagTuple (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] :=
  (FlagPerturbation E F × FlagPerturbation E F) × FlagPerturbation E F

private abbrev Tangent (n : ℕ) := EuclideanSpace ℂ (Fin n)

private def graphImageState {n : ℕ} (a : Tangent n ≃L[ℂ] (E →L[ℂ] F))
    (P : FlagTuple E F) (x : E →L[ℂ] F) : Tangent n × (Tangent n × Tangent n) × Tangent n :=
  (a.symm x, (a.symm (graphImageSlope P.1.1 x), a.symm (graphImageSlope P.1.2 x)),
    a.symm (graphImageSlope P.2 x))

omit [CompleteSpace F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
private theorem exists_nhds_graphImageState {n : ℕ} (a : Tangent n ≃L[ℂ] (E →L[ℂ] F))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : Set (FlagTuple E F), M ∈ 𝓝 0 ∧ ∃ S : Set (E →L[ℂ] F), S ∈ 𝓝 0 ∧
      ∀ P ∈ M, ∀ x ∈ S, ‖graphImageState a P x‖ < ε ∧
        IsUnit (graphImageFirst P.1.1 x) ∧ IsUnit (graphImageFirst P.1.2 x) ∧
        IsUnit (graphImageFirst P.2 x) := by
  let D := FlagTuple E F
  let Y := E →L[ℂ] F
  let p (g : D → FlagPerturbation E F) (z : D × Y) : FlagPerturbation E F × Y := (g z.1, z.2)
  have hLimit (g : D → FlagPerturbation E F) (hg : Continuous g) (h₀ : g 0 = 0) :
      Tendsto (p g) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    have hc : Continuous (p g) := (hg.comp continuous_fst).prodMk continuous_snd
    have he : p g (0, 0) = (0, 0) := Prod.ext h₀ rfl
    exact he ▸ hc.continuousAt.tendsto
  let g₀ : D → FlagPerturbation E F := fun P ↦ P.1.1
  let g₁ : D → FlagPerturbation E F := fun P ↦ P.1.2
  let g₂ : D → FlagPerturbation E F := Prod.snd
  have h₀ := hLimit g₀ (continuous_fst.comp continuous_fst) rfl
  have h₁ := hLimit g₁ (continuous_snd.comp continuous_fst) rfl
  have h₂ := hLimit g₂ continuous_snd rfl
  have hA : Tendsto a.symm (𝓝 (0 : Y)) (𝓝 (0 : Tangent n)) := by
    simpa only [map_zero] using (a.symm.continuous.continuousAt (x := (0 : Y))).tendsto
  let image (t : FlagPerturbation E F × Y) : Y := graphImageSlope t.1 t.2
  have hImage : Tendsto image (𝓝 (0, 0)) (𝓝 0) := tendsto_graphImageSlope (E := E) (F := F)
  have hValue (g : D → FlagPerturbation E F)
      (hg : Tendsto (p g) (𝓝 (0, 0)) (𝓝 (0, 0))) :
      Tendsto (fun z : D × Y ↦ a.symm (graphImageSlope (g z.1) z.2)) (𝓝 (0, 0)) (𝓝 0) := by
    change Tendsto (a.symm ∘ (image ∘ p g)) (𝓝 (0, 0)) (𝓝 0)
    exact hA.comp (hImage.comp hg)
  have hSnd : Tendsto (Prod.snd : D × Y → Y) (𝓝 (0, 0)) (𝓝 0) :=
    (continuous_snd.continuousAt (x := ((0, 0) : D × Y))).tendsto
  have hRaw : Tendsto (fun z : D × Y ↦ graphImageState a z.1 z.2) (𝓝 (0, 0)) (𝓝 0) :=
    (hA.comp hSnd).prodMk_nhds
      (((hValue g₀ h₀).prodMk_nhds (hValue g₁ h₁)).prodMk_nhds (hValue g₂ h₂))
  have hSmall : ∀ᶠ z : D × Y in 𝓝 (0, 0), ‖graphImageState a z.1 z.2‖ < ε := by
    simpa only [Metric.mem_ball, dist_zero_right] using hRaw.eventually (Metric.ball_mem_nhds _ hε)
  have hUnit := eventually_unit_graphImageFirst (E := E) (F := F)
  have hGood : ∀ᶠ z : D × Y in 𝓝 (0, 0), ‖graphImageState a z.1 z.2‖ < ε ∧
      IsUnit (graphImageFirst (g₀ z.1) z.2) ∧ IsUnit (graphImageFirst (g₁ z.1) z.2) ∧
      IsUnit (graphImageFirst (g₂ z.1) z.2) :=
    hSmall.and ((h₀.eventually hUnit).and ((h₁.eventually hUnit).and (h₂.eventually hUnit)))
  rw [nhds_prod_eq] at hGood
  obtain ⟨M, hM, S, hS, hNear⟩ := eventually_prod_iff.mp hGood
  exact ⟨{P | M P}, hM, {x | S x}, hS, fun _ hP _ hx ↦ hNear hP hx⟩

/-- The three incidence conditions on a plane for independently perturbed flag steps. -/
def graphFlagIncidence {ι κ ζ : Type*}
    (G : ι → Submodule ℂ (E × F)) (H : κ → Submodule ℂ (E × F))
    (J : ζ → Submodule ℂ (E × F)) (d : ι → ℕ) (e : κ → ℕ) (f : ζ → ℕ)
    (P : FlagTuple E F) (X : Submodule ℂ (E × F)) : Prop :=
  Module.finrank ℂ X = Module.finrank ℂ E ∧
    (∀ i, d i ≤ Module.finrank ℂ ↥(X ⊓ (G i).comap (flagPerturbationOperator P.1.1).toLinearMap)) ∧
    (∀ i, e i ≤ Module.finrank ℂ ↥(X ⊓ (H i).comap (flagPerturbationOperator P.1.2).toLinearMap)) ∧
    (∀ i, f i ≤ Module.finrank ℂ ↥(X ⊓ (J i).comap (flagPerturbationOperator P.2).toLinearMap))

/-- Transverse graph directions determine a unique incident plane once
all nearby incidence witnesses can be confined to a sufficiently small
graph neighborhood. -/
theorem eventually_existsUnique_graphFlagIncidence_of_confinement
    {n : ℕ} {ι κ ζ : Type*}
    (U V W : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (hSurj : Function.Surjective (schubertQuotientTangent U V W))
    (hKer : (U ⊓ V) ⊓ W = ⊥)
    (a : EuclideanSpace ℂ (Fin n) ≃L[ℂ] (E →L[ℂ] F))
    (G : ι → Submodule ℂ (E × F)) (H : κ → Submodule ℂ (E × F))
    (J : ζ → Submodule ℂ (E × F)) (d : ι → ℕ) (e : κ → ℕ) (f : ζ → ℕ)
    (hG : ∀ u, u ∈ U ↔ ∀ i, d i ≤ Module.finrank ℂ ↥((a u).toLinearMap.graph ⊓ G i))
    (hH : ∀ v, v ∈ V ↔ ∀ i, e i ≤ Module.finrank ℂ ↥((a v).toLinearMap.graph ⊓ H i))
    (hJ : ∀ w, w ∈ W ↔ ∀ i, f i ≤ Module.finrank ℂ ↥((a w).toLinearMap.graph ⊓ J i))
    (hConfined : ∀ N : Set (E →L[ℂ] F), N ∈ 𝓝 0 →
      ∀ᶠ P : FlagTuple E F in 𝓝 0, ∀ X, graphFlagIncidence G H J d e f P X →
        ∃ x ∈ N, X = x.toLinearMap.graph) :
    ∀ᶠ P : FlagTuple E F in 𝓝 0, ∃! X, graphFlagIncidence G H J d e f P X := by
  let T := EuclideanSpace ℂ (Fin n)
  let D := FlagTuple E F
  obtain ⟨N, hN, hState⟩ := exists_nhds_eventually_existsUnique_flagGraphResiduals U V W hSurj hKer a
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hN
  obtain ⟨M, hM, S, hS, hNear⟩ := exists_nhds_graphImageState a hε
  let g₀ : D → FlagPerturbation E F := fun P ↦ P.1.1
  let g₁ : D → FlagPerturbation E F := fun P ↦ P.1.2
  let g₂ : D → FlagPerturbation E F := Prod.snd
  have hInvertible (g : D → FlagPerturbation E F) (hg : Continuous g) (h₀ : g 0 = 0) :
      ∀ᶠ P : D in 𝓝 0, (flagPerturbationOperator (g P)).IsInvertible := by
    have ht : Tendsto g (𝓝 0) (𝓝 0) := h₀ ▸ hg.continuousAt.tendsto
    exact ht.eventually eventually_flagPerturbationOperator_isInvertible
  have hExists := eventually_exists_plane_of_transverse_graph_incidence U V W hSurj hKer a
    G H J d e f (fun u ↦ (hG u.val).mp u.property)
    (fun v ↦ (hH v.val).mp v.property) (fun w ↦ (hJ w.val).mp w.property)
  filter_upwards [hState, hExists, hM, hConfined S hS,
    hInvertible g₀ (continuous_fst.comp continuous_fst) rfl,
    hInvertible g₁ (continuous_snd.comp continuous_fst) rfl,
    hInvertible g₂ continuous_snd rfl] with P hStateP hExistsP hMP hConfP hP₀ hP₁ hP₂
  obtain ⟨z, -, hzUnique⟩ := hStateP
  obtain ⟨X, hX⟩ := hExistsP
  have hIdentify (L : Submodule ℂ (E × F)) (hL : graphFlagIncidence G H J d e f P L) :
      L = (a z.1).toLinearMap.graph := by
    obtain ⟨x, hx, rfl⟩ := hConfP L hL
    obtain ⟨hClose, u₀, u₁, u₂⟩ := hNear P hMP x hx
    have r₀ := graphImageSlope_residual P.1.1 x u₀
    have r₁ := graphImageSlope_residual P.1.2 x u₁
    have r₂ := graphImageSlope_residual P.2 x u₂
    have b₀ : a.symm (graphImageSlope P.1.1 x) ∈ U := (hG _).mpr fun i ↦ by
      rw [a.apply_symm_apply, ← finrank_graph_inf_comap_flagPerturbationOperator _ hP₀ _ _ r₀]
      exact hL.2.1 i
    have b₁ : a.symm (graphImageSlope P.1.2 x) ∈ V := (hH _).mpr fun i ↦ by
      rw [a.apply_symm_apply, ← finrank_graph_inf_comap_flagPerturbationOperator _ hP₁ _ _ r₁]
      exact hL.2.2.1 i
    have b₂ : a.symm (graphImageSlope P.2 x) ∈ W := (hJ _).mpr fun i ↦ by
      rw [a.apply_symm_apply, ← finrank_graph_inf_comap_flagPerturbationOperator _ hP₂ _ _ r₂]
      exact hL.2.2.2 i
    let state : T × (U × V) × W := (a.symm x, (⟨_, b₀⟩, ⟨_, b₁⟩), ⟨_, b₂⟩)
    have hStateIn : state ∈ N := by
      apply hBall
      rw [Metric.mem_ball, dist_zero_right]
      exact hClose
    have he : state = z := hzUnique state ⟨hStateIn, by
      simpa only [state, a.apply_symm_apply] using And.intro r₀ (And.intro r₁ r₂)⟩
    simpa only [state, a.apply_symm_apply] using congrArg (fun z ↦ (a z.1).toLinearMap.graph) he
  exact ⟨X, hX, fun L hL ↦ (hIdentify L hL).trans (hIdentify X hX).symm⟩

end QtSelection.LR.Horn
