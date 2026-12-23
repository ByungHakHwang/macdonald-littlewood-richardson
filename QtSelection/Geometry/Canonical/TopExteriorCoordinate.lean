import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Determinant

/-!
# Coordinates on a top exterior power

A finite basis identifies its top exterior power with the coefficient
ring by taking the determinant.
-/

noncomputable section

namespace QtSelection.Geometry.Canonical

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {n : ℕ} (b : Module.Basis (Fin n) R M)

open exteriorPower

/-- The top exterior form is measured in the wedge of the given basis. -/
def topExteriorCoordinate : (⋀[R]^n M) ≃ₗ[R] R := by
  let f := alternatingMapLinearEquiv b.det
  let g := LinearMap.toSpanSingleton R (⋀[R]^n M) (ιMulti R n b)
  apply LinearEquiv.ofLinearMap (f := f) (g := g)
  · apply LinearMap.ext
    intro r
    change f (r • ιMulti R n b) = r
    rw [map_smul, alternatingMapLinearEquiv_apply_ιMulti, Module.Basis.det_self, smul_eq_mul, mul_one]
  · apply exteriorPower.linearMap_ext
    apply Module.Basis.ext_alternating b
    intro i hi
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    change g (f (ιMulti R n (b ∘ σ))) = ιMulti R n (b ∘ σ)
    have hb : g (f (ιMulti R n b)) = ιMulti R n b := by
      rw [alternatingMapLinearEquiv_apply_ιMulti, Module.Basis.det_self, LinearMap.toSpanSingleton_apply,
        one_smul]
    rw [AlternatingMap.map_perm, Units.smul_def, map_zsmul, map_zsmul, hb]

@[simp]
theorem topExteriorCoordinate_ιMulti (v : Fin n → M) :
    topExteriorCoordinate b (ιMulti R n v) = b.det v :=
  alternatingMapLinearEquiv_apply_ιMulti b.det v

/-- The wedge of a basis, with a sign, generates the top exterior power freely. -/
theorem bijective_smul_sign_smul_ιMulti {v : Fin n → M} (hv : ⇑b = v) (s : ℤˣ) :
    Function.Bijective fun a : R => a • (((s : ℤ) : R) • ιMulti R n v) := by
  subst hv
  let u := Units.map (Int.castRingHom R).toMonoidHom s
  have h (a : R) : a • (((s : ℤ) : R) • ιMulti R n b) =
      (topExteriorCoordinate b).symm (u.mulRight a) := by
    rw [LinearEquiv.eq_symm_apply, map_smul, map_smul, topExteriorCoordinate_ιMulti,
      Module.Basis.det_self, smul_eq_mul, smul_eq_mul, mul_one]
    rfl
  rw [funext h]
  exact (topExteriorCoordinate b).symm.bijective.comp u.mulRight.bijective

end QtSelection.Geometry.Canonical
