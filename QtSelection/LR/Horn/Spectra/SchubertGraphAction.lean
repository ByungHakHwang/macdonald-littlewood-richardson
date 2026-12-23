import QtSelection.LR.Horn.Spectra.SchubertGraphDeformation
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Incidence dimensions under the graph action of a flag perturbation

The polynomial graph equation identifies the transported plane with a graph
in the original flag chart. Its intersection dimensions agree with those
of the original plane in the pulled-back flag.
-/

noncomputable section

open Filter
open scoped Topology

namespace QtSelection.LR.Horn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The whole block operator obtained by perturbing the identity. -/
def flagPerturbationOperator (P : FlagPerturbation E F) : (E × F) →L[ℂ] (E × F) :=
  ((ContinuousLinearMap.id ℂ E + P.1).coprod P.2.1).prod
    (P.2.2.1.coprod (ContinuousLinearMap.id ℂ F + P.2.2.2))

private theorem continuous_flagPerturbationOperator :
    Continuous (flagPerturbationOperator (E := E) (F := F)) := by
  let Id := ContinuousLinearMap.id ℂ (E × F)
  have h₁ : Continuous fun P : FlagPerturbation E F ↦
      (ContinuousLinearMap.id ℂ E + P.1).coprod P.2.1 := by fun_prop
  have h₂ : Continuous fun P : FlagPerturbation E F ↦
      P.2.2.1.coprod (ContinuousLinearMap.id ℂ F + P.2.2.2) := by fun_prop
  exact (h₁.prod_mapL ℂ h₂).clm_comp
    (continuous_const : Continuous fun _ : FlagPerturbation E F ↦ Id.prod Id)

@[simp]
theorem flagPerturbationOperator_zero :
    flagPerturbationOperator (0 : FlagPerturbation E F) = ContinuousLinearMap.id ℂ (E × F) := by
  ext z <;> simp [flagPerturbationOperator]

theorem eventually_flagPerturbationOperator_isInvertible [CompleteSpace E] [CompleteSpace F] :
    ∀ᶠ P : FlagPerturbation E F in 𝓝 0, (flagPerturbationOperator P).IsInvertible := by
  have h : (ContinuousLinearMap.id ℂ (E × F)).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℂ (E × F), rfl⟩
  have hcont := (continuous_flagPerturbationOperator (E := E) (F := F)).continuousAt (x := 0)
  rw [ContinuousAt, flagPerturbationOperator_zero] at hcont
  exact hcont.eventually h.eventually_nhds

private theorem finrank_graph [FiniteDimensional ℂ E] (x : E →L[ℂ] F) :
    Module.finrank ℂ x.toLinearMap.graph = Module.finrank ℂ E := by
  rw [LinearMap.graph_eq_range_prod]
  let f := (LinearMap.id : E →ₗ[ℂ] E).prod x.toLinearMap
  have hf : Function.Injective f := fun _ _ h ↦ congrArg Prod.fst h
  exact (LinearEquiv.ofInjective f hf).finrank_eq.symm

/-- Vanishing of the graph residual identifies the image graph under an
invertible block operator. -/
theorem graph_map_flagPerturbationOperator_eq
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (P : FlagPerturbation E F) (hP : (flagPerturbationOperator P).IsInvertible)
    (x y : E →L[ℂ] F) (h : flagGraphResidual P x y = 0) :
    x.toLinearMap.graph.map (flagPerturbationOperator P).toLinearMap = y.toLinearMap.graph := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨z, hz, rfl⟩
    have hz' : z.2 = x z.1 := hz
    have he := congrArg (fun f : E →L[ℂ] F ↦ f z.1) h
    change P.2.2.1 z.1 + (x z.1 - y z.1) + P.2.2.2 (x z.1) -
      y (P.1 z.1) - y (P.2.1 (x z.1)) = 0 at he
    change P.2.2.1 z.1 + (z.2 + P.2.2.2 z.2) =
      y ((z.1 + P.1 z.1) + P.2.1 z.2)
    rw [hz', map_add, map_add]
    exact sub_eq_zero.mp (calc
      _ = P.2.2.1 z.1 + (x z.1 - y z.1) + P.2.2.2 (x z.1) -
          y (P.1 z.1) - y (P.2.1 (x z.1)) := by abel
      _ = 0 := he)
  · rw [← (Submodule.equivMapOfInjective _ hP.injective x.toLinearMap.graph).finrank_eq,
      finrank_graph, finrank_graph]

/-- In a pulled-back flag step, the incidence dimension equals that of the
transported graph in the original flag step. -/
theorem finrank_graph_inf_comap_flagPerturbationOperator
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (P : FlagPerturbation E F) (hP : (flagPerturbationOperator P).IsInvertible)
    (x y : E →L[ℂ] F) (h : flagGraphResidual P x y = 0) (D : Submodule ℂ (E × F)) :
    Module.finrank ℂ ↥(x.toLinearMap.graph ⊓ D.comap (flagPerturbationOperator P).toLinearMap) =
      Module.finrank ℂ ↥(y.toLinearMap.graph ⊓ D) := by
  let f := (flagPerturbationOperator P).toLinearMap
  rw [(Submodule.equivMapOfInjective f hP.injective _).finrank_eq,
    Submodule.map_inf f hP.injective, Submodule.map_comap_eq_of_surjective hP.surjective,
    graph_map_flagPerturbationOperator_eq P hP x y h]

/-- A transverse triple of graph charts yields a plane with the prescribed
incidence dimensions for all sufficiently small perturbations of the flags. -/
theorem eventually_exists_plane_of_transverse_graph_incidence
    [CompleteSpace E] [CompleteSpace F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {n : ℕ} {ι κ ζ : Type*}
    (U V W : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (hSurj : Function.Surjective (schubertQuotientTangent U V W))
    (hKer : (U ⊓ V) ⊓ W = ⊥)
    (a : EuclideanSpace ℂ (Fin n) ≃L[ℂ] (E →L[ℂ] F))
    (G : ι → Submodule ℂ (E × F)) (H : κ → Submodule ℂ (E × F))
    (J : ζ → Submodule ℂ (E × F)) (d : ι → ℕ) (e : κ → ℕ) (f : ζ → ℕ)
    (hG : ∀ (u : U) i, d i ≤ Module.finrank ℂ ↥((a u.val).toLinearMap.graph ⊓ G i))
    (hH : ∀ (v : V) i, e i ≤ Module.finrank ℂ ↥((a v.val).toLinearMap.graph ⊓ H i))
    (hJ : ∀ (w : W) i, f i ≤ Module.finrank ℂ ↥((a w.val).toLinearMap.graph ⊓ J i)) :
    ∀ᶠ P : (FlagPerturbation E F × FlagPerturbation E F) × FlagPerturbation E F in 𝓝 0,
      ∃ X : Submodule ℂ (E × F), Module.finrank ℂ X = Module.finrank ℂ E ∧
        (∀ i, d i ≤ Module.finrank ℂ ↥(X ⊓
          (G i).comap (flagPerturbationOperator P.1.1).toLinearMap)) ∧
        (∀ i, e i ≤ Module.finrank ℂ ↥(X ⊓
          (H i).comap (flagPerturbationOperator P.1.2).toLinearMap)) ∧
        (∀ i, f i ≤ Module.finrank ℂ ↥(X ⊓
          (J i).comap (flagPerturbationOperator P.2).toLinearMap)) := by
  let S := (FlagPerturbation E F × FlagPerturbation E F) × FlagPerturbation E F
  have hNear (g : S → FlagPerturbation E F) (hc : Continuous g) (h₀ : g 0 = 0) :
      ∀ᶠ P in 𝓝 (0 : S), (flagPerturbationOperator (g P)).IsInvertible := by
    have ht : Tendsto g (𝓝 0) (𝓝 0) := h₀ ▸ hc.continuousAt.tendsto
    exact ht.eventually eventually_flagPerturbationOperator_isInvertible
  have h₀ := hNear (fun P ↦ P.1.1) (continuous_fst.comp continuous_fst) rfl
  have h₁ := hNear (fun P ↦ P.1.2) (continuous_snd.comp continuous_fst) rfl
  have h₂ := hNear Prod.snd continuous_snd rfl
  filter_upwards [eventually_flagGraphResiduals_eq_zero U V W hSurj hKer a, h₀, h₁, h₂]
    with P h0 hP₀ hP₁ hP₂
  obtain ⟨y, u, v, w, hr₀, hr₁, hr₂⟩ := h0
  refine ⟨(a y).toLinearMap.graph, finrank_graph (a y), ?_, ?_, ?_⟩
  · intro i
    rw [finrank_graph_inf_comap_flagPerturbationOperator _ hP₀ _ _ hr₀]
    exact hG u i
  · intro i
    rw [finrank_graph_inf_comap_flagPerturbationOperator _ hP₁ _ _ hr₁]
    exact hH v i
  · intro i
    rw [finrank_graph_inf_comap_flagPerturbationOperator _ hP₂ _ _ hr₂]
    exact hJ w i

end QtSelection.LR.Horn
