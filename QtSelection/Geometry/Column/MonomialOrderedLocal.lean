import QtSelection.Geometry.Column.MonomialLocalFiber
import QtSelection.Geometry.Character.MonomialFiberLocal

/-!
# The ordered local ring of the monomial point

Localizing the Hilbert chart at the monomial point also localizes its finite
ordered algebra at the unique point over it.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

private def quotientMapMaximalIdealEquivTensor {R U L : Type u}
    [CommRing R] [IsLocalRing R] [CommRing U] [CommRing L] [Algebra R U] [Algebra R L]
    (e : IsLocalRing.ResidueField R ≃ₐ[R] L) :
    (U ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R U)) ≃+* L ⊗[R] U :=
  let e' : (R ⧸ IsLocalRing.maximalIdeal R) ≃ₐ[R] L := e
  (Algebra.TensorProduct.quotIdealMapEquivQuotTensor U (IsLocalRing.maximalIdeal R)).toRingEquiv.trans
    (Algebra.TensorProduct.congr (S := R) e' (AlgEquiv.refl : U ≃ₐ[R] U)).toRingEquiv

private theorem isLocalRing_of_finite_quotient_map_maximalIdeal {R B L : Type u}
    [CommRing R] [IsLocalRing R] [CommRing B] [CommRing L] [IsLocalRing L]
    [Algebra R B] [Module.Finite R B]
    (e : (B ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R B)) ≃+* L) : IsLocalRing B := by
  let I := (IsLocalRing.maximalIdeal R).map (algebraMap R B)
  let f : B →+* L := e.toRingHom.comp (Ideal.Quotient.mk I)
  have hf : Function.Surjective f := e.surjective.comp Ideal.Quotient.mk_surjective
  have hker : RingHom.ker f = I := by
    ext b
    change e (Ideal.Quotient.mk I b) = 0 ↔ b ∈ I
    rw [← map_zero e, e.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  let p := (IsLocalRing.maximalIdeal L).comap f
  have hp : p.IsMaximal := Ideal.comap_isMaximal_of_surjective f hf
  let _ : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  refine IsLocalRing.of_unique_max_ideal ⟨p, hp, ?_⟩
  intro q hq
  have hqR : q.comap (algebraMap R B) = IsLocalRing.maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal q)
  have hkerq : RingHom.ker f ≤ q := by
    rw [hker]
    exact Ideal.map_le_iff_le_comap.mpr hqR.ge
  have hqL : q.map f = IsLocalRing.maximalIdeal L :=
    IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.map_of_surjective_of_ker_le hf hkerq)
  change q = (IsLocalRing.maximalIdeal L).comap f
  rw [← hqL, Ideal.comap_map_of_surjective f hf, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hkerq]

variable (K : Type u) [Field K] [Algebra ℚ K] (μ : YoungDiagram)

private abbrev diagramIndex (_ : Type u) (ν : YoungDiagram) : FerrersIndex.{u} ν.card :=
  diagramFerrersIndex ν

local notation "D" => diagramIndex K μ
local notation "T" => reducedOrderedChartRing K D
local notation "A" => monomialChartLocalRing K μ
local notation "B" => monomialOrderedLocalRing K μ
local notation "F" => monomialIsospectralFiberRing K μ

local instance : Algebra A K := monomialChartLocalPointAlgebra K μ


/-- The residue quotient of the ordered local algebra is the actual ordered fibre. -/
def monomialOrderedLocalResidueQuotientEquiv :
    (B ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B)) ≃+* F :=
  (quotientMapMaximalIdealEquivTensor (U := B) (monomialChartLocalResidueEquiv K μ)).trans
    (monomialOrderedLocalFiberEquiv K μ).toRingEquiv

/-- There is exactly one point of the ordered local algebra over the monomial point. -/
theorem monomialOrderedLocalRing_isLocalRing (hμ : 0 < μ.card) : IsLocalRing B := by
  let _ : Module.Finite A B := orderedChartFiberRing_finite K D A hμ
  let _ : IsLocalRing F := Character.monomialIsospectralFiberRing_isLocalRing K μ hμ
  exact @isLocalRing_of_finite_quotient_map_maximalIdeal A B F _ _ _ _ _ _ _
    (monomialOrderedLocalResidueQuotientEquiv K μ)

section Localization

/-- The natural map from the reduced ordered chart to its localized algebra. -/
abbrev monomialOrderedLocalChartAlgebra : Algebra T B := Algebra.TensorProduct.rightAlgebra

local instance : Algebra T B := monomialOrderedLocalChartAlgebra K μ

/-- The monomial ordered point as a prime of the reduced ordered chart. -/
def monomialOrderedLocalPrime (hμ : 0 < μ.card) : Ideal T :=
  let _ : IsLocalRing B := monomialOrderedLocalRing_isLocalRing K μ hμ
  (IsLocalRing.maximalIdeal B).comap (algebraMap T B)

instance monomialOrderedLocalPrime_isPrime (hμ : 0 < μ.card) :
    (monomialOrderedLocalPrime K μ hμ).IsPrime := by
  let _ : IsLocalRing B := monomialOrderedLocalRing_isLocalRing K μ hμ
  exact (IsLocalRing.maximalIdeal B).comap_isPrime (algebraMap T B)

private theorem isLocalization_atPrime_maximalIdeal_comap {R U : Type u}
    [CommRing R] [CommRing U] [IsLocalRing U] [Algebra R U]
    (M : Submonoid R) [IsLocalization M U] :
    IsLocalization ((IsLocalRing.maximalIdeal U).comap (algebraMap R U)).primeCompl U := by
  refine IsLocalization.of_le M _ ?_ ?_
  · intro x hx h
    exact ((IsLocalRing.mem_maximalIdeal (algebraMap R U x)).mp h)
      (IsLocalization.map_units U (⟨x, hx⟩ : M))
  · intro x hx
    by_contra hu
    exact hx ((IsLocalRing.mem_maximalIdeal (algebraMap R U x)).mpr hu)

/-- Base localization of the ordered chart is its localization at the unique
prime over the rational monomial point. -/
theorem monomialOrderedLocalRing_isLocalization_atPrime (hμ : 0 < μ.card) :
    IsLocalization (monomialOrderedLocalPrime K μ hμ).primeCompl B := by
  let _ : IsLocalRing B := monomialOrderedLocalRing_isLocalRing K μ hμ
  let S := Algebra.algebraMapSubmonoid T (monomialChartMaximalIdeal K μ).primeCompl
  let _ : IsLocalization S B := IsLocalization.tensorRight (S := T) A (monomialChartMaximalIdeal K μ).primeCompl
  exact isLocalization_atPrime_maximalIdeal_comap (U := B) S

/-- The localized ordered chart is the actual stalk at its monomial prime. -/
def monomialOrderedLocalRingEquivAtPrime (hμ : 0 < μ.card) :
    B ≃ₐ[T] Localization.AtPrime (monomialOrderedLocalPrime K μ hμ) :=
  let _ := monomialOrderedLocalRing_isLocalization_atPrime K μ hμ
  IsLocalization.algEquiv (monomialOrderedLocalPrime K μ hμ).primeCompl B _

end Localization

end QtSelection.Geometry.MonomialChart.Atlas
