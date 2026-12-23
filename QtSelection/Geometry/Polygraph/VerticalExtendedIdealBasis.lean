import QtSelection.Geometry.Polygraph.PartialEliminationSubideal
import QtSelection.Geometry.Polygraph.SpecialArrangementQuotientBasis
import QtSelection.Geometry.Polygraph.VerticalPolynomialQuotientBaseChange

/-!
# Recognizing the basis of an extended ideal on the generic fibre

Once the ambient lifted basis exists, compatibility with an extended
ideal needs only its exact generic elimination comparison. Compare the
generic coefficients in that already global basis.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Polygraph

open Module

variable (V A : Type*) [CommRing V] [IsDomain V] [CommRing A] [Algebra V A]
variable {β : Type*} (groundBasis : Basis β V A) (bound : β → ℕ)
variable (J : Ideal (Polynomial A)) (ground : ℕ → Ideal A)

local notation "F" => FractionRing V
local notation "Q" => Polynomial A ⧸ J
local notation "B" => F ⊗[V] A

local instance genericGroundRightAlgebra : Algebra A B := Algebra.TensorProduct.rightAlgebra

local notation "J₁" => J.map (Polynomial.mapRingHom (algebraMap A B))
local instance genericRelationIsTwoSided : (J₁).IsTwoSided :=
  ⟨fun z hz ↦ mul_comm z _ ▸ (J₁).mul_mem_left z hz⟩

local notation "Ix" => Σ i : β, Fin (bound i)

set_option maxHeartbeats 1000000 in
/-- The lifted basis is compatible with an extended ideal when the ordinary
and extended elimination comparisons hold after generic scalar extension. -/
theorem polynomialQuotientBasis_span_extendedIdeal_of_generic
    (b : Basis Ix V Q)
    (hb : ∀ i : Ix, b i = Ideal.Quotient.mk J (Polynomial.monomial i.2.val (groundBasis i.1)))
    (hGround : ∀ d, (ground d).restrictScalars V = Submodule.span V (groundBasis '' {i | bound i ≤ d}))
    (hGeneric : polynomialEliminationScalarComparison V A F J ground)
    (I : Ideal A) (s : Set β) (hI : I.restrictScalars V = Submodule.span V (groundBasis '' s))
    (hExtended : polynomialEliminationScalarComparison V A F (J ⊔ I.map Polynomial.C)
      (fun d ↦ I ⊔ ground d)) :
    (I.map (algebraMap A Q)).restrictScalars V = Submodule.span V (b '' {i | i.1 ∈ s}) := by
  let L := I.map (algebraMap A Q)
  let I₁ := I.map (algebraMap A B)
  let L₁ := I₁.map ((Ideal.Quotient.mk J₁).comp Polynomial.C)
  let b₁ := groundBasis.baseChange F
  have hgen (d : ℕ) : partialEliminationIdeal J₁ (d + 1) = (ground d).map (algebraMap A B) := hGeneric d
  have hspan (d : ℕ) : (partialEliminationIdeal J₁ (d + 1)).restrictScalars F =
      Submodule.span F (b₁ '' {i | bound i ≤ d}) := by
    rw [hgen, ideal_map_scalarBaseChange_eq_span V A F groundBasis (ground d) _ (hGround d)]
  have hbaseI : I₁.restrictScalars F = Submodule.span F (b₁ '' s) :=
    ideal_map_scalarBaseChange_eq_span V A F groundBasis I s hI
  have hbaseExt (d : ℕ) : partialEliminationIdeal (J₁ ⊔ I₁.map Polynomial.C) (d + 1) =
      I₁ ⊔ partialEliminationIdeal J₁ (d + 1) := by
    have h := hExtended d
    change partialEliminationIdeal ((J ⊔ I.map Polynomial.C).map
        (Polynomial.mapRingHom (algebraMap A B))) (d + 1) = (I ⊔ ground d).map (algebraMap A B) at h
    have hCoeff : (I.map Polynomial.C).map (Polynomial.mapRingHom (algebraMap A B)) =
        I₁.map Polynomial.C := by
      change _ = (I.map (algebraMap A B)).map Polynomial.C
      rw [Ideal.map_map, Ideal.map_map, Polynomial.mapRingHom_comp_C]
    rw [Ideal.map_sup, hCoeff, Ideal.map_sup] at h
    rw [hgen]
    exact h
  let D := partialEliminationBasis b₁ bound J₁ hspan
  have hD : L₁.restrictScalars F = Submodule.span F (D '' {i | i.1 ∈ s}) :=
    partialEliminationBasis_span_extendedIdeal b₁ bound J₁ hspan I₁ s hbaseI hbaseExt
  let e := polynomialQuotientScalarBaseChangeEquiv V A F J
  let g : Q →+* F ⊗[V] Q := (Algebra.TensorProduct.includeRight : Q →ₐ[V] F ⊗[V] Q).toRingHom
  have hLift (i : Ix) : e ((b.baseChange F) i) = D i := by
    rw [Basis.baseChange_apply, hb, polynomialQuotientScalarBaseChangeEquiv_one_tmul_mk,
      Polynomial.map_monomial]
    rw [show D i = Ideal.Quotient.mk J₁ (Polynomial.monomial i.2.val (b₁ i.1)) from
      partialEliminationBasis_apply b₁ bound J₁ hspan i, Basis.baseChange_apply]
    rfl
  have hmap : (L.map g).map e.toRingHom = L₁ := by
    dsimp only [L, L₁, I₁]
    rw [Ideal.map_map, Ideal.map_map, Ideal.map_map]
    congr 1
    ext a
    change e ((1 : F) ⊗ₜ[V] Ideal.Quotient.mk J (Polynomial.C a)) = _
    rw [polynomialQuotientScalarBaseChangeEquiv_one_tmul_mk, Polynomial.map_C]
    rfl
  have hLbase : (L.restrictScalars V).baseChange F = (L.map g).restrictScalars F :=
    TensorProduct.AlgebraTensorModule.range_lTensor_idealMap F F L
  apply submodule_eq_span_of_fractionBaseChange b (L.restrictScalars V) {i | i.1 ∈ s}
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    have hi' : groundBasis i.1 ∈ I := by
      change groundBasis i.1 ∈ I.restrictScalars V
      rw [hI]
      exact Submodule.subset_span ⟨i.1, hi, rfl⟩
    rw [hb, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul]
    exact L.mul_mem_right _ (Ideal.mem_map_of_mem (algebraMap A Q) hi')
  · apply (Submodule.map_le_map_iff_of_injective (f := e.toLinearMap) e.injective _ _).mp
    rw [hLbase, Submodule.map_span, Set.image_image]
    have hImage : (fun i : Ix ↦ e ((b.baseChange F) i)) '' {i | i.1 ∈ s} =
        D '' {i | i.1 ∈ s} := Set.image_congr fun i _ ↦ hLift i
    change ((L.map g).restrictScalars F).map e.toLinearMap ≤
      Submodule.span F ((fun i : Ix ↦ e ((b.baseChange F) i)) '' {i | i.1 ∈ s})
    rw [hImage, ← hD]
    rintro _ ⟨x, hx, rfl⟩
    change e x ∈ L₁
    rw [← hmap]
    exact Ideal.mem_map_of_mem _ hx

end QtSelection.Geometry.Polygraph
