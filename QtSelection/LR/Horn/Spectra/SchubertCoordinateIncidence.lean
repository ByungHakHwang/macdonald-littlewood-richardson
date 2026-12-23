import QtSelection.LR.Horn.Spectra.SchubertFlagFrames

/-!
# Spectral incidence in variable inverse-frame coordinates

The local graph intersection persists for arbitrary nearby inverse frames.
Each family of flag steps uses a single moving frame.
-/

noncomputable section

open Filter
open scoped Topology Matrix

namespace QtSelection.LR.Horn


variable {n : ℕ} {ι : Type*}

/-- Existence of a plane with prescribed intersection dimensions with all
steps of three inverse-frame flags. -/
def CoordinateFlagIncidence {V : Type*} [AddCommGroup V] [Module ℂ V]
    (r : ℕ) (S : Fin 3 → ι → Finset (Fin n)) (k : Fin 3 → ι → ℕ)
    (T : Fin 3 → V →ₗ[ℂ] (Fin n → ℂ)) : Prop :=
  ∃ X : Submodule ℂ V, Module.finrank ℂ X = r ∧
    ∀ j i, k j i ≤ Module.finrank ℂ ↥(X ⊓ (flagCoordinateSubspace (S j i)).comap (T j))

section Transfer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private def framePerturbation (e : (E × F) ≃L[ℂ] (Fin n → ℂ))
    (x : (E × F) →L[ℂ] (Fin n → ℂ)) : FlagPerturbation E F :=
  flagPerturbationOfOperator (e.symm.toContinuousLinearMap.comp x)

private theorem continuous_framePerturbation (e : (E × F) ≃L[ℂ] (Fin n → ℂ)) :
    Continuous (framePerturbation e) :=
  continuous_flagPerturbationOfOperator.comp (continuous_const.clm_comp continuous_id)

private theorem framePerturbation_self (e : (E × F) ≃L[ℂ] (Fin n → ℂ)) :
    framePerturbation e e.toContinuousLinearMap = 0 := by
  unfold framePerturbation
  have h : e.symm.toContinuousLinearMap.comp e.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (E × F) :=
    ContinuousLinearMap.ext fun v ↦ e.symm_apply_apply v
  rw [h, flagPerturbationOfOperator_id]

private theorem comp_flagPerturbationOperator_framePerturbation
    (e : (E × F) ≃L[ℂ] (Fin n → ℂ)) (x : (E × F) →L[ℂ] (Fin n → ℂ)) :
    e.toContinuousLinearMap.comp (flagPerturbationOperator (framePerturbation e x)) = x := by
  rw [framePerturbation, flagPerturbationOperator_ofOperator]
  apply ContinuousLinearMap.ext
  intro v
  exact e.apply_symm_apply (x v)

/-- A property of the three independently perturbed inverse frames holds
on a neighborhood of the base frame tuple. -/
theorem eventually_of_frameBlockPerturbations
    (Q : (Fin 3 → (E × F) →ₗ[ℂ] (Fin n → ℂ)) → Prop)
    (e : Fin 3 → (E × F) ≃L[ℂ] (Fin n → ℂ))
    (h : ∀ᶠ P : (FlagPerturbation E F × FlagPerturbation E F) × FlagPerturbation E F
      in 𝓝 0, Q (fun j ↦
        ((e j).toContinuousLinearMap.comp (flagPerturbationOperator (![P.1.1, P.1.2, P.2] j))).toLinearMap)) :
    ∀ᶠ T : Fin 3 → (E × F) →L[ℂ] (Fin n → ℂ) in 𝓝 (fun j ↦ (e j).toContinuousLinearMap),
      Q (fun j ↦ (T j).toLinearMap) := by
  let X := Fin 3 → (E × F) →L[ℂ] (Fin n → ℂ)
  let P (t : X) := ((framePerturbation (e 0) (t 0), framePerturbation (e 1) (t 1)),
    framePerturbation (e 2) (t 2))
  have hC : Continuous P :=
    (((continuous_framePerturbation (e 0)).comp (continuous_apply 0)).prodMk
      ((continuous_framePerturbation (e 1)).comp (continuous_apply 1))).prodMk
      ((continuous_framePerturbation (e 2)).comp (continuous_apply 2))
  have h0 : P (fun j ↦ (e j).toContinuousLinearMap) = 0 := by
    simp [P, framePerturbation_self]
  have hT : Tendsto P (𝓝 (fun j ↦ (e j).toContinuousLinearMap)) (𝓝 0) :=
    h0 ▸ hC.continuousAt.tendsto
  filter_upwards [hT.eventually h] with t hNear
  have he : (fun j : Fin 3 ↦ ((e j).toContinuousLinearMap.comp
      (flagPerturbationOperator (![(P t).1.1, (P t).1.2, (P t).2] j))).toLinearMap) =
      (fun j ↦ (t j).toLinearMap) := by
    funext j
    fin_cases j <;> simp [P, comp_flagPerturbationOperator_framePerturbation]
  exact he ▸ hNear

/-- The block chart parameterization covers a neighborhood of an arbitrary
triple of base inverse frames. -/
theorem eventually_coordinateFlagIncidence_of_block_perturbations
    (r : ℕ) (S : Fin 3 → ι → Finset (Fin n)) (k : Fin 3 → ι → ℕ)
    (e : Fin 3 → (E × F) ≃L[ℂ] (Fin n → ℂ))
    (h : ∀ᶠ P : (FlagPerturbation E F × FlagPerturbation E F) × FlagPerturbation E F
      in 𝓝 0, CoordinateFlagIncidence r S k (fun j ↦
        ((e j).toContinuousLinearMap.comp (flagPerturbationOperator (![P.1.1, P.1.2, P.2] j))).toLinearMap)) :
    ∀ᶠ T : Fin 3 → (E × F) →L[ℂ] (Fin n → ℂ) in 𝓝 (fun j ↦ (e j).toContinuousLinearMap),
      CoordinateFlagIncidence r S k (fun j ↦ (T j).toLinearMap) :=
  eventually_of_frameBlockPerturbations (CoordinateFlagIncidence r S k) e h

end Transfer

end QtSelection.LR.Horn
