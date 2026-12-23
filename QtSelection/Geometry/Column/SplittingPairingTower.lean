import QtSelection.Geometry.SignIdeal

/-!
# Perfect product pairings in a tower

Composing the functionals for two perfect product pairings gives a perfect
product pairing over the bottom ring.
-/

noncomputable section

namespace QtSelection.Geometry.Column

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The pairing associated to a functional by multiplying its two arguments. -/
def splittingProductPairing (τ : A →ₗ[R] R) : A →ₗ[R] A →ₗ[R] R :=
  (LinearMap.mul R A).compr₂ₛₗ τ

@[simp] theorem splittingProductPairing_apply (τ : A →ₗ[R] R) (a b : A) :
    splittingProductPairing τ a b = τ (a * b) := rfl

theorem splittingProductPairing_isPerfect (τ : A →ₗ[R] R)
    (hτ : Function.Surjective (splittingProductPairing τ)) : SignIdeal.IsPerfect τ := by
  intro φ
  obtain ⟨b, hb⟩ := hτ φ
  refine ⟨b, fun a ↦ ?_⟩
  simpa only [splittingProductPairing_apply, mul_comm] using LinearMap.congr_fun hb a

/-- The identity functional pairs the base ring perfectly with itself. -/
theorem splittingProductPairing_id_bijective (R : Type*) [CommRing R] :
    Function.Bijective (splittingProductPairing (LinearMap.id : R →ₗ[R] R)) := by
  let e := LinearMap.ringLmapEquivSelf R R R
  have h : ⇑(splittingProductPairing (LinearMap.id : R →ₗ[R] R)) = ⇑e.symm := by
    funext a
    apply e.injective
    simp [e]
  rw [h]
  exact e.symm.bijective

/-- Multiplying the functional by a unit preserves perfection. -/
theorem splittingProductPairing_bijective_smul {r : R} (hr : IsUnit r) (τ : A →ₗ[R] R)
    (hτ : Function.Bijective (splittingProductPairing τ)) :
    Function.Bijective (splittingProductPairing (r • τ)) := by
  have h : ⇑(splittingProductPairing (r • τ)) =
      (fun φ : A →ₗ[R] R ↦ r • φ) ∘ splittingProductPairing τ := by
    funext a
    apply LinearMap.ext
    intro b
    rfl
  rw [h]
  exact hr.smul_bijective.comp hτ

/-- Pulling back the functional along an algebra isomorphism preserves perfection. -/
theorem splittingProductPairing_bijective_comp_algEquiv {B : Type*} [CommRing B] [Algebra R B]
    (e : B ≃ₐ[R] A) (τ : A →ₗ[R] R) (hτ : Function.Bijective (splittingProductPairing τ)) :
    Function.Bijective (splittingProductPairing (τ.comp e.toLinearEquiv.toLinearMap)) := by
  let pull := LinearEquiv.congrLeft R R e.symm.toLinearEquiv
  have h : ⇑(splittingProductPairing (τ.comp e.toLinearEquiv.toLinearMap)) =
      ⇑pull ∘ splittingProductPairing τ ∘ e := by
    funext a
    apply LinearMap.ext
    intro b
    change τ (e (a * b)) = τ (e a * e b)
    rw [map_mul]
  rw [h]
  exact pull.bijective.comp (hτ.comp e.bijective)

section Dual

variable {B M : Type*} [CommRing B] [Algebra R B]
  [AddCommMonoid M] [Module R M] [Module B M] [IsScalarTower R B M]

/-- A perfect product functional on `B` identifies the `B`-linear dual of
a `B`-module with its `R`-linear dual by composition. -/
theorem splittingDualComp_bijective (τ : B →ₗ[R] R)
    (hτ : Function.Bijective (splittingProductPairing τ)) :
    Function.Bijective (fun f : M →ₗ[B] B ↦ τ.comp (f.restrictScalars R)) := by
  constructor
  · intro f g h
    apply LinearMap.ext
    intro a
    apply hτ.injective
    apply LinearMap.ext
    intro b
    simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, map_smul, smul_eq_mul,
      splittingProductPairing_apply, mul_comm] using LinearMap.congr_fun h (b • a)
  · intro ℓ
    let e := LinearEquiv.ofBijective (splittingProductPairing τ) hτ
    let g (a : M) : B := e.symm (ℓ.comp ((LinearMap.toSpanSingleton B M a).restrictScalars R))
    have hg (a : M) (b : B) : τ (g a * b) = ℓ (b • a) :=
      LinearMap.congr_fun (e.apply_symm_apply _) b
    let f : M →ₗ[B] B :=
      { toFun := g
        map_add' := fun a a' ↦ by
          apply hτ.injective
          apply LinearMap.ext
          intro b
          change τ (g (a + a') * b) = τ ((g a + g a') * b)
          rw [hg, smul_add, add_mul, map_add, map_add, hg, hg]
        map_smul' := fun b a ↦ by
          apply hτ.injective
          apply LinearMap.ext
          intro c
          change τ (g (b • a) * c) = τ ((b * g a) * c)
          rw [hg, smul_smul, show b * g a * c = g a * (c * b) by ac_rfl, hg] }
    refine ⟨f, LinearMap.ext fun a ↦ ?_⟩
    change τ (g a) = ℓ a
    simpa only [mul_one, one_smul] using hg a 1

end Dual

variable {B : Type*} [CommRing B] [Algebra R B] [Algebra B A] [IsScalarTower R B A]

/-- Perfection of the multiplication pairing is preserved when composing
the two functionals along a tower of algebras. -/
theorem splittingProductPairing_bijective_comp (τ : B →ₗ[R] R) (σ : A →ₗ[B] B)
    (hτ : Function.Bijective (splittingProductPairing τ))
    (hσ : Function.Bijective (splittingProductPairing σ)) :
    Function.Bijective (splittingProductPairing (τ.comp (σ.restrictScalars R))) :=
  (splittingDualComp_bijective (M := A) τ hτ).comp hσ

end QtSelection.Geometry.Column
