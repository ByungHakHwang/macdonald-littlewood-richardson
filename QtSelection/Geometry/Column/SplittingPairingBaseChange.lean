import QtSelection.Geometry.Column.SplittingPairingTower
import Mathlib.LinearAlgebra.Dual.BaseChange

/-!
# Base change of perfect product pairings

Dualizing a finite free module commutes with scalar extension. Under this
identification, a product pairing extends to the product pairing of the
extended functional.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Column

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable [Module.Free R A] [Module.Finite R A]

/-- A perfect product pairing on a finite free algebra remains perfect after
arbitrary scalar extension. -/
theorem splittingProductPairing_bijective_baseChange (S : Type*) [CommRing S] [Algebra R S]
    (τ : A →ₗ[R] R) (hτ : Function.Bijective (splittingProductPairing τ)) :
    Function.Bijective (splittingProductPairing (Module.Dual.baseChange S τ)) := by
  let e : A ≃ₗ[R] Module.Dual R A := LinearEquiv.ofBijective (splittingProductPairing τ) hτ
  let ibc : IsBaseChange S (TensorProduct.mk R S A 1) := TensorProduct.isBaseChange R A S
  let es : (S ⊗[R] A) ≃ₗ[S] Module.Dual S (S ⊗[R] A) :=
    (e.baseChange R S A (Module.Dual R A)).trans ibc.toDualBaseChange
  let b := Module.Free.chooseBasis R A
  have he : es.toLinearMap = splittingProductPairing (Module.Dual.baseChange S τ) := by
    apply (b.baseChange S).ext
    intro i
    apply (b.baseChange S).ext
    intro j
    simp only [Module.Basis.baseChange_apply]
    change ibc.toDualBaseChange (e.baseChange R S A (Module.Dual R A) ((1 : S) ⊗ₜ[R] b i))
        (TensorProduct.mk R S A 1 (b j)) =
      splittingProductPairing (Module.Dual.baseChange S τ) ((1 : S) ⊗ₜ[R] b i)
        ((1 : S) ⊗ₜ[R] b j)
    rw [LinearEquiv.baseChange_tmul, IsBaseChange.toDualBaseChange_tmul]
    simp [e, splittingProductPairing_apply, Algebra.smul_def]
  rw [← he]
  exact es.bijective

end QtSelection.Geometry.Column
