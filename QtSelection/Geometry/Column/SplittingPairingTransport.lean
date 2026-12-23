import QtSelection.Geometry.Column.SplittingPairingTower

/-!
# Transport of perfect multiplication pairings along a change of coordinates
-/

noncomputable section

namespace QtSelection.Geometry.Column

variable {R R' A A' : Type*} [CommRing R] [CommRing R'] [CommRing A] [CommRing A']
variable [Algebra R A] [Algebra R' A']

/-- A compatible isomorphism on the coefficient and algebra rings transports perfection. -/
theorem splittingProductPairing_bijective_of_ringEquiv
    (eR : R ≃+* R') (eA : A ≃+* A')
    (hC : ∀ r : R, eA (algebraMap R A r) = algebraMap R' A' (eR r))
    (τ : A →ₗ[R] R) (τ' : A' →ₗ[R'] R')
    (hT : ∀ a : A, eR (τ a) = τ' (eA a))
    (hP : Function.Bijective (splittingProductPairing τ')) :
    Function.Bijective (splittingProductPairing τ) := by
  have hInv (r : R') : eA.symm (algebraMap R' A' r) = algebraMap R A (eR.symm r) := by
    apply eA.injective
    rw [eA.apply_symm_apply, hC, eR.apply_symm_apply]
  constructor
  · intro x y hxy
    apply eA.injective
    apply hP.1
    apply LinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := eA.surjective z
    rw [splittingProductPairing_apply, splittingProductPairing_apply, ← map_mul, ← map_mul, ← hT, ← hT]
    exact congrArg eR (DFunLike.congr_fun hxy w)
  · intro φ
    let ψ : A' →ₗ[R'] R' :=
      { toFun := fun w ↦ eR (φ (eA.symm w))
        map_add' x y := by simp only [map_add]
        map_smul' r x := by
          change eR (φ (eA.symm (r • x))) = r * eR (φ (eA.symm x))
          rw [Algebra.smul_def r x, map_mul, hInv, ← Algebra.smul_def, map_smul,
            smul_eq_mul, map_mul, eR.apply_symm_apply] }
    obtain ⟨b, hb⟩ := hP.2 ψ
    refine ⟨eA.symm b, ?_⟩
    apply LinearMap.ext
    intro x
    apply eR.injective
    rw [splittingProductPairing_apply, hT, map_mul, eA.apply_symm_apply]
    have he := DFunLike.congr_fun hb (eA x)
    change τ' (b * eA x) = eR (φ (eA.symm (eA x))) at he
    rw [eA.symm_apply_apply] at he
    exact he

end QtSelection.Geometry.Column
