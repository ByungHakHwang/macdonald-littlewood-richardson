import QtSelection.LR.Horn.Spectra.AdjointSemisimplicity
import QtSelection.LR.Horn.Spectra.PluckerTensorAdjoint

/-!
# Simplicity from a cyclic one-dimensional eigenspace

Orthogonal projections onto invariant subspaces commute with the
action. A projection can therefore either contain or annihilate a
cyclic vector whose eigenspace is a line.
-/

noncomputable section

open scoped InnerProductSpace MonoidAlgebra

namespace QtSelection.LR.Horn

variable {G E : Type*} [Monoid G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
private theorem subrepresentation_eq_top_of_cyclic_mem (ρ : Representation ℂ G E) (v : E)
    (hV : Submodule.span ℂ (Set.range fun g ↦ ρ g v) = ⊤)
    (U : Subrepresentation ρ) (hv : v ∈ U) : U = ⊤ := by
  apply Subrepresentation.toSubmodule_injective
  apply top_unique
  change ⊤ ≤ U.toSubmodule
  rw [← hV]
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact U.apply_mem_toSubmodule g hv

/-- A nonzero cyclic vector spanning an eigenspace of one action
operator forces every subrepresentation to be trivial or full. -/
theorem subrepresentation_eq_bot_or_top_of_cyclic_eigenline
    (ρ : Representation ℂ G E) (adj : G → G) (hAdj : ∀ g x y, ⟪x,ρ g y⟫_ℂ = ⟪ρ (adj g) x,y⟫_ℂ)
    (v : E) (hv : v ≠ 0) (hV : Submodule.span ℂ (Set.range fun g ↦ ρ g v) = ⊤)
    (g₀ : G) (c : ℂ) (hEig : ρ g₀ v = c • v) (hLine : ∀ x, ρ g₀ x = c • x → ∃ z : ℂ, x = z • v)
    (U : Subrepresentation ρ) : U = ⊥ ∨ U = ⊤ := by
  let W := U.toSubmodule
  let P := W.starProjection
  have hCom : P (ρ g₀ v) = ρ g₀ (P v) :=
    starProjection_commutes_of_adjoint_stable W (ρ g₀) (ρ (adj g₀)) (hAdj g₀)
      (fun _ hx ↦ U.apply_mem_toSubmodule g₀ hx) (fun _ hx ↦ U.apply_mem_toSubmodule (adj g₀) hx) v
  rw [hEig, map_smul] at hCom
  obtain ⟨z,hz⟩ := hLine _ hCom.symm
  have hPmem : P v ∈ W := (W.orthogonalProjectionOnto v).property
  have hId : P (P v) = P v := Submodule.starProjection_eq_self_iff.mpr hPmem
  have hP₂ : P (P v) = (z*z) • v := by
    calc
      P (P v) = P (z • v) := congrArg (fun x ↦ P x) hz
      _ = z • P v := map_smul P z v
      _ = (z*z) • v := by rw [hz, smul_smul]
  have hzz : z*z = z := smul_left_injective ℂ hv (hP₂.symm.trans (hId.trans hz))
  rcases mul_eq_zero.mp (show z*(z-1) = 0 by rw [mul_sub, mul_one, hzz, sub_self]) with hz₀ | hz₁
  · left
    have hProj₀ : P v = 0 := hz.trans (by rw [hz₀, zero_smul])
    have hVorth : v ∈ Wᗮ := by
      have h := W.sub_starProjection_mem_orthogonal v
      change v - P v ∈ Wᗮ at h
      rwa [hProj₀, sub_zero] at h
    let V := adjointSubrepresentationOrthogonal ρ adj hAdj U
    have hTop := subrepresentation_eq_top_of_cyclic_mem ρ v hV V hVorth
    have hWtop : Wᗮ = ⊤ := congrArg Subrepresentation.toSubmodule hTop
    apply Subrepresentation.toSubmodule_injective
    exact (W.orthogonal_eq_top_iff.mp hWtop)
  · right
    have hProj : P v = v := hz.trans (by rw [sub_eq_zero.mp hz₁, one_smul])
    exact subrepresentation_eq_top_of_cyclic_mem ρ v hV U (hProj ▸ hPmem)

end QtSelection.LR.Horn
