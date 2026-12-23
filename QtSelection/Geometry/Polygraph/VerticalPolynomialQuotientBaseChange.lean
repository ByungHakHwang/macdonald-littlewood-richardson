import QtSelection.Geometry.Polygraph.PartialEliminationBaseChange
import QtSelection.Geometry.Polygraph.PartialEliminationBasis

/-!
# Base changing a monogenic quotient along the scalar ring

The ground algebra and its monogenic extension can both be extended from
the scalar ring. The common lift of every selected basis vector has the
same coefficient and power after base change.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Polygraph

open Module

set_option quotPrecheck false
set_option hygiene false
local notation "B" => T ⊗[V] A
set_option hygiene true

variable (V A T : Type*) [CommRing V] [CommRing A] [CommRing T] [Algebra V A] [Algebra V T]

local instance verticalQuotientTensorRightAlgebra : Algebra A B := Algebra.TensorProduct.rightAlgebra

section TensorSwap

variable (S : Type*) [CommRing S] [Algebra V S] [Algebra A S] [IsScalarTower V A S]

private def nestedTensorScalarEquiv : B ⊗[A] S ≃ₐ[T] T ⊗[V] S where
  __ := ((Algebra.TensorProduct.comm A B S).toRingEquiv.trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[A] S)
        (Algebra.TensorProduct.commRight V A T).symm).toRingEquiv).trans
      ((Algebra.TensorProduct.cancelBaseChange V A A S T).toRingEquiv.trans
        (Algebra.TensorProduct.comm V S T).toRingEquiv)
  commutes' t := by
    change ((Algebra.TensorProduct.comm V S T)
      (Algebra.TensorProduct.cancelBaseChange V A A S T ((1 : S) ⊗ₜ[A] ((1 : A) ⊗ₜ[V] t)))) =
      t ⊗ₜ[V] (1 : S)
    simp

private theorem nestedTensorScalarEquiv_tmul (t : T) (s : S) :
    nestedTensorScalarEquiv V A T S ((t ⊗ₜ[V] (1 : A)) ⊗ₜ[A] s) = t ⊗ₜ[V] s := by
  change ((Algebra.TensorProduct.comm V S T)
      (Algebra.TensorProduct.cancelBaseChange V A A S T (s ⊗ₜ[A] ((1 : A) ⊗ₜ[V] t)))) = _
  simp

end TensorSwap

/-- Extend a monogenic quotient from the scalar ring of the ground algebra. -/
def polynomialQuotientScalarBaseChangeEquiv (J : Ideal (Polynomial A)) :
    T ⊗[V] (Polynomial A ⧸ J) ≃ₐ[T]
      Polynomial B ⧸ J.map (Polynomial.mapRingHom (algebraMap A B)) :=
  (nestedTensorScalarEquiv V A T (Polynomial A ⧸ J)).symm.trans
    ((polynomialQuotientTensorEquiv A B J).restrictScalars T)

@[simp]
theorem polynomialQuotientScalarBaseChangeEquiv_tmul_mk (J : Ideal (Polynomial A))
    (t : T) (p : Polynomial A) :
    polynomialQuotientScalarBaseChangeEquiv V A T J (t ⊗ₜ[V] Ideal.Quotient.mk J p) =
      Ideal.Quotient.mk (J.map (Polynomial.mapRingHom (algebraMap A B)))
        ((p.map (algebraMap A B)) * Polynomial.C (algebraMap T B t)) := by
  have he : (nestedTensorScalarEquiv V A T (Polynomial A ⧸ J)).symm
      (t ⊗ₜ[V] Ideal.Quotient.mk J p) = (t ⊗ₜ[V] (1 : A)) ⊗ₜ[A] Ideal.Quotient.mk J p := by
    apply (nestedTensorScalarEquiv V A T (Polynomial A ⧸ J)).injective
    rw [AlgEquiv.apply_symm_apply, nestedTensorScalarEquiv_tmul]
  rw [polynomialQuotientScalarBaseChangeEquiv, AlgEquiv.trans_apply, he]
  change polynomialQuotientTensorEquiv A B J ((t ⊗ₜ[V] (1 : A)) ⊗ₜ[A] Ideal.Quotient.mk J p) = _
  rw [polynomialQuotientTensorEquiv_tmul_mk]
  let L := J.map (Polynomial.mapRingHom (algebraMap A B))
  let a : B := t ⊗ₜ[V] (1 : A)
  let z : Polynomial B ⧸ L := Ideal.Quotient.mk L (p.map (algebraMap A B))
  have hs : a • z = algebraMap B (Polynomial B ⧸ L) a * z := Algebra.smul_def a z
  change a • z = Ideal.Quotient.mk L (p.map (algebraMap A B) * Polynomial.C a)
  rw [hs]
  change Ideal.Quotient.mk L (Polynomial.C a) * Ideal.Quotient.mk L (p.map (algebraMap A B)) = _
  rw [← map_mul, mul_comm]

@[simp]
theorem polynomialQuotientScalarBaseChangeEquiv_one_tmul_mk (J : Ideal (Polynomial A))
    (p : Polynomial A) :
    polynomialQuotientScalarBaseChangeEquiv V A T J ((1 : T) ⊗ₜ[V] Ideal.Quotient.mk J p) =
      Ideal.Quotient.mk (J.map (Polynomial.mapRingHom (algebraMap A B))) (p.map (algebraMap A B)) := by
  rw [polynomialQuotientScalarBaseChangeEquiv_tmul_mk, map_one, Polynomial.C_1, mul_one]

/-- Ground ideals spanned by selected basis vectors retain the same indices
after arbitrary scalar extension. -/
theorem ideal_map_scalarBaseChange_eq_span {β : Type*} (b : Basis β V A) (I : Ideal A) (s : Set β)
    (hI : I.restrictScalars V = Submodule.span V (b '' s)) :
    (I.map (algebraMap A B)).restrictScalars T = Submodule.span T (b.baseChange T '' s) := by
  change (I.map (Algebra.TensorProduct.includeRight : A →ₐ[V] B)).restrictScalars T = _
  rw [← TensorProduct.AlgebraTensorModule.range_lTensor_idealMap T T I]
  change (I.restrictScalars V).baseChange T = _
  rw [hI, Submodule.baseChange_span, Set.image_image]
  congr 1
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, Basis.baseChange_apply T b i⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, (Basis.baseChange_apply T b i).symm⟩

/-- The bounded elimination comparison over an extension of the scalar ring. -/
def polynomialEliminationScalarComparison (J : Ideal (Polynomial A)) (ground : ℕ → Ideal A) : Prop :=
  ∀ d, partialEliminationIdeal (J.map (Polynomial.mapRingHom (algebraMap A B))) (d + 1) =
    (ground d).map (algebraMap A B)

/-- Flat scalar extension converts a comparison of mapped ideals into a comparison
of the extended bounded relations. -/
theorem polynomialEliminationScalarComparison_of_flat [Module.Flat V T]
    (J : Ideal (Polynomial A)) (ground : ℕ → Ideal A)
    (h : ∀ d, (partialEliminationIdeal J (d + 1)).map (algebraMap A B) = (ground d).map (algebraMap A B)) :
    polynomialEliminationScalarComparison V A T J ground := by
  let e := Algebra.TensorProduct.commRight V A T
  let : Module.Flat A B := Module.Flat.of_linearEquiv e.symm.toLinearEquiv
  intro d
  rw [partialEliminationIdeal_map_of_flat]
  exact h d

section Basis

variable {β : Type*} (b : Basis β V A) (bound : β → ℕ) (J : Ideal (Polynomial A))
variable (ground : ℕ → Ideal A)
local notation "Jₜ" => J.map (Polynomial.mapRingHom (algebraMap A B))

/-- Exact partial elimination in an extension of the scalar ring gives the
lifted basis in that extension. -/
def polynomialQuotientScalarBasis
    (hGround : ∀ d, (ground d).restrictScalars V = Submodule.span V (b '' {i | bound i ≤ d}))
    (hElim : ∀ d, partialEliminationIdeal Jₜ (d + 1) = (ground d).map (algebraMap A B)) :
    Basis (Σ i : β, Fin (bound i)) T (T ⊗[V] (Polynomial A ⧸ J)) :=
  (partialEliminationBasis (b.baseChange T) bound Jₜ (fun d => by
    rw [hElim d, ideal_map_scalarBaseChange_eq_span V A T b (ground d) _ (hGround d)])).map
      (polynomialQuotientScalarBaseChangeEquiv V A T J).symm.toLinearEquiv

@[simp]
theorem polynomialQuotientScalarBasis_apply
    (hGround : ∀ d, (ground d).restrictScalars V = Submodule.span V (b '' {i | bound i ≤ d}))
    (hElim : ∀ d, partialEliminationIdeal Jₜ (d + 1) = (ground d).map (algebraMap A B))
    (i : Σ j : β, Fin (bound j)) :
    polynomialQuotientScalarBasis V A T b bound J ground hGround hElim i =
      (1 : T) ⊗ₜ[V] Ideal.Quotient.mk J (Polynomial.monomial i.2.val (b i.1)) := by
  apply (polynomialQuotientScalarBaseChangeEquiv V A T J).injective
  rw [polynomialQuotientScalarBasis, Basis.map_apply]
  change (polynomialQuotientScalarBaseChangeEquiv V A T J)
    ((polynomialQuotientScalarBaseChangeEquiv V A T J).symm _) = _
  rw [AlgEquiv.apply_symm_apply, partialEliminationBasis_apply,
    polynomialQuotientScalarBaseChangeEquiv_one_tmul_mk, Polynomial.map_monomial]
  congr 2
  rw [Basis.baseChange_apply]
  rfl

end Basis

end QtSelection.Geometry.Polygraph
