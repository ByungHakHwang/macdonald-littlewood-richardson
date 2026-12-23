import QtSelection.Algebra.SplitComplexDeterminant
import QtSelection.Geometry.Column.SplittingPairingTower
import QtSelection.Geometry.Punctual.TensorSignPairing

/-!
# Tensor products of perfect finite projective sign pairings
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.SignIdeal

open Column

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B]
variable [Module.Finite R A] [Module.Projective R A]

/-- Tensoring the two multiplication pairings preserves perfection when
the first input algebra is finite projective. -/
theorem isPerfect_tensorProjection_of_finiteProjective
    {p : A →ₗ[R] R} {q : B →ₗ[R] R} (hp : IsPerfect p) (hq : IsPerfect q) :
    IsPerfect (tensorProjection p q) := by
  let f := splittingProductPairing p
  let g := splittingProductPairing q
  let d := QtSelection.Algebra.tensorProductDualEquiv (R := R) (M := A) (N := B)
  have hp' : Function.Surjective f := by
    intro l
    obtain ⟨a, ha⟩ := hp l
    refine ⟨a, LinearMap.ext fun b ↦ ?_⟩
    simpa only [f, splittingProductPairing_apply, mul_comm a b] using ha b
  have hq' : Function.Surjective g := by
    intro l
    obtain ⟨a, ha⟩ := hq l
    refine ⟨a, LinearMap.ext fun b ↦ ?_⟩
    simpa only [g, splittingProductPairing_apply, mul_comm a b] using ha b
  have hPair : d.toLinearMap.comp (TensorProduct.map f g) =
      splittingProductPairing (tensorProjection p q) := by
    apply TensorProduct.ext'
    intro a b
    apply TensorProduct.ext'
    intro x y
    simp only [d, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
      QtSelection.Algebra.tensorProductDualEquiv_tmul, splittingProductPairing_apply,
      Algebra.TensorProduct.tmul_mul_tmul, tensorProjection_tmul, f, g]
  apply splittingProductPairing_isPerfect
  rw [← hPair]
  exact d.surjective.comp (TensorProduct.map_surjective hp' hq')

end QtSelection.Geometry.SignIdeal
