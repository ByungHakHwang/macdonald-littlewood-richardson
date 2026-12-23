import QtSelection.Geometry.DeterminantLaw.AlternatingTensor
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TensorAction

/-!
# Scalar action of the ordered-plane invariants

An invariant polynomial in the ordered coordinates commutes with the action
of slot permutations. Over a rational algebra it thus acts by a scalar on
the alternating tensor line of a free module of the matching rank.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.MonomialChart.Atlas

open DeterminantLaw

universe u

variable (S : Type u) [CommRing S] {R : Type u} [CommRing R] [Algebra S R] {n : ℕ}
variable (x y : Matrix (OrderedLabel.{u} n) (OrderedLabel.{u} n) R) (hxy : Commute x y)

theorem orderedTensorAction_alternating {p : OrderedCoordinateRing S n}
    (hp : p ∈ orderedInvariantSubalgebra S n) :
    IsAlternating R (orderedTensorAction S x y hxy p *ᵥ alternatingVector R) := by
  intro σ a
  let v := alternatingVector R (ι := OrderedLabel.{u} n)
  have hShift : v ∘ (tensorSlotEquiv σ (OrderedLabel.{u} n)).symm = permSign R σ • v := by
    funext b
    change v (b ∘ σ) = permSign R σ * v b
    exact alternatingVector_isAlternating R σ b
  have h := orderedTensorAction_mulVec_invariant S x y hxy σ hp v
  rw [hShift, Matrix.mulVec_smul] at h
  exact (congrFun h a).symm

/-- Evaluate an invariant at the scalar by which it acts on the alternating line. -/
def orderedTensorScalar [Algebra ℚ R] : orderedInvariantSubalgebra S n →ₐ[S] R :=
  alternatingScalarHom R ((orderedTensorAction S x y hxy).comp (orderedInvariantSubalgebra S n).val)
    (fun p ↦ orderedTensorAction_alternating S x y hxy p.property)

theorem orderedTensorScalar_apply [Algebra ℚ R] (p : orderedInvariantSubalgebra S n) :
    orderedTensorScalar S x y hxy p = (orderedTensorAction S x y hxy p *ᵥ alternatingVector R) id :=
  rfl

end QtSelection.Geometry.MonomialChart.Atlas
