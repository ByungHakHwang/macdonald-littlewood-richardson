import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Exterior duality for finite projective modules
-/

noncomputable section

namespace QtSelection.Algebra

open Module

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Exterior evaluation commutes with the dual of a linear map. -/
theorem exteriorPairingDual_comp_map (f : M →ₗ[R] N) (n : ℕ) :
    (exteriorPower.pairingDual R M n).comp (exteriorPower.map n f.dualMap) =
      (exteriorPower.map n f).dualMap.comp (exteriorPower.pairingDual R N n) := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro α
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    exteriorPower.map_apply_ιMulti, LinearMap.dualMap_apply,
    exteriorPower.pairingDual_ιMulti_ιMulti, Function.comp_apply]

variable (R M)

/-- Exterior powers preserve finite projectivity. -/
theorem exteriorPower_projective_of_finite_projective
    [Module.Finite R M] [Module.Projective R M] (n : ℕ) :
    Module.Projective R (⋀[R]^n M) := by
  obtain ⟨_, p, i, _, _, hpi⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  have h : (exteriorPower.map n p).comp (exteriorPower.map n i) = LinearMap.id := by
    rw [← exteriorPower.map_comp, hpi, exteriorPower.map_id]
  exact Module.Projective.of_split _ _ h

/-- A finite projective module has perfect exterior evaluation in every degree. -/
theorem exteriorPairingDual_bijective_of_finite_projective
    [Module.Finite R M] [Module.Projective R M] (n : ℕ) :
    Function.Bijective (exteriorPower.pairingDual R M n) := by
  obtain ⟨d, p, i, _, _, hpi⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let F := Fin d → R
  have hFree := exteriorPower.bijective_pairingDual R F n
  have hDualSplit : (exteriorPower.map n i.dualMap).comp (exteriorPower.map n p.dualMap) =
      LinearMap.id := by
    rw [← exteriorPower.map_comp, LinearMap.dualMap_comp_dualMap, hpi,
      LinearMap.dualMap_id, exteriorPower.map_id]
  have hSplit : (exteriorPower.map n i).dualMap.comp (exteriorPower.map n p).dualMap =
      LinearMap.id := by
    rw [LinearMap.dualMap_comp_dualMap, ← exteriorPower.map_comp, hpi,
      exteriorPower.map_id, LinearMap.dualMap_id]
  constructor
  · intro x y hxy
    have hLeft : Function.LeftInverse (exteriorPower.map n i.dualMap)
        (exteriorPower.map n p.dualMap) := fun z ↦ DFunLike.congr_fun hDualSplit z
    apply hLeft.injective
    apply hFree.injective
    have h := exteriorPairingDual_comp_map p n
    exact (DFunLike.congr_fun h x).trans
      ((congrArg (exteriorPower.map n p).dualMap hxy).trans (DFunLike.congr_fun h y).symm)
  · intro z
    obtain ⟨y, hy⟩ := hFree.surjective ((exteriorPower.map n p).dualMap z)
    refine ⟨exteriorPower.map n i.dualMap y, ?_⟩
    exact (DFunLike.congr_fun (exteriorPairingDual_comp_map i n) y).trans
      ((congrArg (exteriorPower.map n i).dualMap hy).trans (DFunLike.congr_fun hSplit z))

/-- The canonical exterior duality equivalence for a finite projective module. -/
def exteriorDualEquivOfFiniteProjective [Module.Finite R M] [Module.Projective R M] (n : ℕ) :
    (⋀[R]^n (Dual R M)) ≃ₗ[R] Dual R (⋀[R]^n M) :=
  LinearEquiv.ofBijective (exteriorPower.pairingDual R M n)
    (exteriorPairingDual_bijective_of_finite_projective R M n)

@[simp]
theorem exteriorDualEquivOfFiniteProjective_toLinearMap
    [Module.Finite R M] [Module.Projective R M] (n : ℕ) :
    (exteriorDualEquivOfFiniteProjective R M n).toLinearMap = exteriorPower.pairingDual R M n := rfl

end QtSelection.Algebra
