import QtSelection.Geometry.Polygraph.VerticalPolynomialQuotientBaseChange

/-!
# The monogenic presentation of quotients by extended ideals

Quotienting a monogenic algebra by a ground ideal adds the polynomial
ideal of its constants. This presentation commutes with scalar extension
and separates the finite comaximal component test for reducedness.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Polygraph

variable (V A T : Type*) [CommRing V] [CommRing A] [CommRing T] [Algebra V A] [Algebra V T]

local notation "B" => T ⊗[V] A

local instance extendedPresentationRightAlgebra : Algebra A B := Algebra.TensorProduct.rightAlgebra

variable (J : Ideal (Polynomial A)) (I : Ideal A)

local notation "Q" => Polynomial A ⧸ J
local notation "L" => I.map (algebraMap A Q)
local instance constantIdealIsTwoSided : (L).IsTwoSided :=
  ⟨fun z hz ↦ mul_comm z _ ▸ (L).mul_mem_left z hz⟩

local notation "Jₜ" => J.map (Polynomial.mapRingHom (algebraMap A B))
local notation "Iₜ" => I.map (algebraMap A B)

/-- The quotient by the extended ground ideal has the enlarged monogenic relation ideal. -/
def polynomialExtendedIdealQuotientEquiv : (Q ⧸ L) ≃ₐ[V] Polynomial A ⧸ (J ⊔ I.map Polynomial.C) := by
  have h : (I.map Polynomial.C).map (Ideal.Quotient.mkₐ V J) = L := by
    change (I.map Polynomial.C).map (Ideal.Quotient.mk J) = L
    rw [Ideal.map_map]
    rfl
  exact (Ideal.quotientEquivAlgOfEq V h.symm).trans (DoubleQuot.quotQuotEquivQuotSupₐ V J (I.map Polynomial.C))

private def tensorExtendedIdealQuotientEquiv :
    T ⊗[V] (Q ⧸ L) ≃ₐ[T] T ⊗[V] (Polynomial A ⧸ (J ⊔ I.map Polynomial.C)) :=
  Algebra.TensorProduct.congr AlgEquiv.refl (polynomialExtendedIdealQuotientEquiv V A J I)

private theorem map_extendedPolynomialRelations :
    (J ⊔ I.map Polynomial.C).map (Polynomial.mapRingHom (algebraMap A B)) =
      Jₜ ⊔ (Iₜ).map Polynomial.C := by
  rw [Ideal.map_sup, Ideal.map_map, Ideal.map_map, Polynomial.mapRingHom_comp_C]

/-- After scalar extension, the quotient by the ground ideal still has the
original monogenic relation ideal together with the imposed constants. -/
def polynomialExtendedIdealScalarBaseChangeEquiv :
    T ⊗[V] (Q ⧸ L) ≃ₐ[T] Polynomial B ⧸ (Jₜ ⊔ (Iₜ).map Polynomial.C) :=
  ((tensorExtendedIdealQuotientEquiv V A T J I).trans
    (polynomialQuotientScalarBaseChangeEquiv V A T (J ⊔ I.map Polynomial.C))).trans
      (Ideal.quotientEquivAlgOfEq T (map_extendedPolynomialRelations V A T J I))

/-- A radical mapped relation ideal gives a reduced quotient after scalar extension. -/
theorem polynomialExtendedIdealScalarBaseChange_isReduced_of_mapped_radical
    (hRad : ((J ⊔ I.map Polynomial.C).map (Polynomial.mapRingHom (algebraMap A B))).IsRadical) :
    IsReduced (T ⊗[V] (Q ⧸ L)) := by
  let E := polynomialExtendedIdealScalarBaseChangeEquiv V A T J I
  let M : Ideal (Polynomial B) := Jₜ ⊔ (Iₜ).map Polynomial.C
  have hM : M.IsRadical := by
    change (Jₜ ⊔ (Iₜ).map Polynomial.C).IsRadical
    rw [← map_extendedPolynomialRelations V A T J I]
    exact hRad
  let : IsReduced (Polynomial B ⧸ M) := by
    constructor
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply hM
    obtain ⟨d, hd⟩ := hx
    exact Ideal.mem_radical_iff.mpr ⟨d, Ideal.Quotient.eq_zero_iff_mem.mp (by rwa [map_pow])⟩
  exact isReduced_of_injective E.toRingHom E.injective

end QtSelection.Geometry.Polygraph
