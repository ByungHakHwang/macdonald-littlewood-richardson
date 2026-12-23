import QtSelection.Geometry.Polygraph.OpenBasisDescent
import QtSelection.Geometry.Polygraph.SpecialArrangementVerticalTorsion
import QtSelection.Geometry.Polygraph.VerticalPolynomialQuotientBaseChange

/-!
# Descent of the special-arrangement basis from vertical opens

After the native elimination comparisons on the vertical opens and on the
generic vertical fibre, the common lifted vectors give a basis over the
whole vertical polynomial ring.
-/

noncomputable section

open scoped TensorProduct

set_option backward.isDefEq.respectTransparency.types false

namespace QtSelection.Geometry.Polygraph

open Module

variable (K : Type*) [Field K] (ι κ : Type*) [Fintype ι] [LinearOrder ι]
variable (original : Finset ι) (added : Finset κ)

local notation "V" => VerticalRing K ι
local notation "A" => CoordinateRing K ι κ
local notation "S" => SpecialArrangementRing K ι κ original added
local notation "J" => specialArrangementIdeal K ι κ original added
local notation "F" => FractionRing V

local instance scalarTensorGroundAlgebra (T : Type*) [CommRing T] [Algebra V T] : Algebra A (T ⊗[V] A) :=
  Algebra.TensorProduct.rightAlgebra

/-- The local elimination identity needed after extension of the vertical scalars. -/
def specialArrangementEliminationComparison (T : Type*) [CommRing T] [Algebra V T] : Prop :=
  polynomialEliminationScalarComparison V A T J (fun d ↦ arrangementIdeal K ι κ (d + 1) original added)

variable {β : Type*}

/-- The lifts of a ground basis with given cutoffs descend from the generic
fibre and the vertical opens, once the elimination ideals compare there. -/
def specialArrangementBasisOfVerticalComparisons (b : Basis β V A) (bound : β → ℕ)
    (hGround : ∀ d, (arrangementIdeal K ι κ (d + 1) original added).restrictScalars V =
      Submodule.span V (b '' {i | bound i ≤ d}))
    (hGeneric : specialArrangementEliminationComparison K ι κ original added F)
    (hOpen : ∀ p : Option (ι × ι), specialArrangementEliminationComparison K ι κ original added
      (Localization.Away (verticalOpenDenominator K ι p))) : Basis (Σ i : β, Fin (bound i)) V S := by
  let v (i : Σ j : β, Fin (bound j)) : S := Ideal.Quotient.mk J (Polynomial.monomial i.2.val (b i.1))
  let g : S →ₐ[V] F ⊗[V] S := Algebra.TensorProduct.includeRight
  let ground := fun d ↦ arrangementIdeal K ι κ (d + 1) original added
  let B := polynomialQuotientScalarBasis V A F b bound J ground hGround hGeneric
  have hB (i : Σ j : β, Fin (bound j)) : B i = g (v i) :=
    polynomialQuotientScalarBasis_apply V A F b bound J ground hGround hGeneric i
  have hBeq : (B : (Σ i : β, Fin (bound i)) → F ⊗[V] S) = fun i ↦ g (v i) := funext hB
  refine basisOfSpansOnVerticalOpens K ι g.toAddMonoidHom
    (specialArrangement_genericInclude_injective K ι κ original added) ?_ v
    (hBeq ▸ B.linearIndependent) ?_ ?_
  · intro r x
    change g (r • x) = _
    rw [map_smul]
    exact (IsScalarTower.algebraMap_smul F r _).symm
  · intro x
    change g x ∈ Submodule.span F (Set.range fun i ↦ g (v i))
    rw [← hBeq, B.span_eq]
    trivial
  · intro p
    let D := Submonoid.powers (verticalOpenDenominator K ι p)
    let T := Localization.Away (verticalOpenDenominator K ι p)
    let B' := polynomialQuotientScalarBasis V A T b bound J ground hGround (hOpen p)
    let e := LocalizedModule.equivTensorProduct D S
    let C := B'.map e.symm
    have hC (i : Σ j : β, Fin (bound j)) : C i = LocalizedModule.mkLinearMap D S (v i) := by
      change e.symm (B' i) = _
      rw [polynomialQuotientScalarBasis_apply, LocalizedModule.equivTensorProduct_symm_apply_tmul_one]
      rfl
    rw [← show (C : (Σ j : β, Fin (bound j)) → LocalizedModule D S) =
      (fun i ↦ LocalizedModule.mkLinearMap D S (v i)) from funext hC]
    exact C.span_eq

@[simp]
theorem specialArrangementBasisOfVerticalComparisons_apply (b : Basis β V A) (bound : β → ℕ)
    (hGround : ∀ d, (arrangementIdeal K ι κ (d + 1) original added).restrictScalars V =
      Submodule.span V (b '' {i | bound i ≤ d}))
    (hGeneric : specialArrangementEliminationComparison K ι κ original added F)
    (hOpen : ∀ p : Option (ι × ι), specialArrangementEliminationComparison K ι κ original added
      (Localization.Away (verticalOpenDenominator K ι p))) (i : Σ j : β, Fin (bound j)) :
    specialArrangementBasisOfVerticalComparisons K ι κ original added b bound hGround hGeneric hOpen i =
      Ideal.Quotient.mk J (Polynomial.monomial i.2.val (b i.1)) := by
  simp only [specialArrangementBasisOfVerticalComparisons, basisOfSpansOnVerticalOpens,
    basisOfSpansOnOpenDenominators, basisOfClearsAwayFromPrimes, Basis.mk_apply]

end QtSelection.Geometry.Polygraph
