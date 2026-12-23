module

public import QtSelection.Geometry.Punctual.DimensionTrdeg
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Dimension of affine products over a field

Noether normalization of each factor gives an integral map from a
polynomial ring in the sum of the two numbers of variables. The affine
product therefore has dimension at most the sum of the factor dimensions.
-/

public section

open scoped TensorProduct

namespace QtSelection.Geometry.Punctual

open Algebra Algebra.TensorProduct

private theorem tensorProduct_map_isIntegral {K P Q A B : Type*} [CommRing K]
    [CommRing P] [CommRing Q] [CommRing A] [CommRing B]
    [Algebra K P] [Algebra K Q] [Algebra K A] [Algebra K B]
    (f : P →ₐ[K] A) (g : Q →ₐ[K] B) (hf : f.IsIntegral) (hg : g.IsIntegral) :
    (Algebra.TensorProduct.map f g).IsIntegral := by
  let F := (Algebra.TensorProduct.map f g).toRingHom
  let iP := (includeLeft : P →ₐ[K] (P ⊗[K] Q)).toRingHom
  let iQ := (includeRight : Q →ₐ[K] (P ⊗[K] Q)).toRingHom
  let iA := (includeLeft : A →ₐ[K] (A ⊗[K] B)).toRingHom
  let iB := (includeRight : B →ₐ[K] (A ⊗[K] B)).toRingHom
  have hL : iA.comp f.toRingHom = F.comp iP := by
    ext p : 1
    change f p ⊗ₜ[K] 1 = Algebra.TensorProduct.map f g (p ⊗ₜ[K] 1)
    rw [Algebra.TensorProduct.map_tmul, map_one]
  have hR : iB.comp g.toRingHom = F.comp iQ := by
    ext q : 1
    change 1 ⊗ₜ[K] g q = Algebra.TensorProduct.map f g (1 ⊗ₜ[K] q)
    rw [Algebra.TensorProduct.map_tmul, map_one]
  have hLeft (a : A) : F.IsIntegralElem (a ⊗ₜ[K] (1 : B)) :=
    RingHom.isIntegralElem.of_comp iP F (hL ▸ (hf a).map iA)
  have hRight (b : B) : F.IsIntegralElem ((1 : A) ⊗ₜ[K] b) :=
    RingHom.isIntegralElem.of_comp iQ F (hR ▸ (hg b).map iB)
  change ∀ x, F.IsIntegralElem x
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    simpa using RingHom.IsIntegralElem.mul F (hLeft a) (hRight b)
  | add a b ha hb => exact RingHom.IsIntegralElem.add F ha hb

private theorem ringKrullDim_eq_of_normalizingHom {K A : Type*}
    [Field K] [CommRing A] [Algebra K A] {n : ℕ}
    (f : MvPolynomial (Fin n) K →ₐ[K] A) (hInjective : Function.Injective f) (hIntegral : f.IsIntegral) :
    ringKrullDim A = n := by
  let P := MvPolynomial (Fin n) K
  let : Algebra P A := f.toRingHom.toAlgebra
  let : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr hInjective
  let : Algebra.IsIntegral P A := ⟨hIntegral⟩
  rw [ringKrullDim_eq_of_integral_algebra P A]
  simp [P, Nat.card_eq_fintype_card]

/-- The affine product of finite-type algebras over a field has Krull
dimension at most the sum of the factor dimensions. -/
theorem ringKrullDim_tensorProduct_le {K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B] :
    ringKrullDim (A ⊗[K] B) ≤ ringKrullDim A + ringKrullDim B := by
  cases subsingleton_or_nontrivial (A ⊗[K] B) with
  | inl h =>
    rw [ringKrullDim_eq_bot_of_subsingleton (R := A ⊗[K] B)]
    exact bot_le
  | inr h =>
    let : Nontrivial A := (includeLeft : A →ₐ[K] (A ⊗[K] B)).toRingHom.domain_nontrivial
    let : Nontrivial B := (includeRight : B →ₐ[K] (A ⊗[K] B)).toRingHom.domain_nontrivial
    obtain ⟨n, f, hf, hfInt⟩ := exists_integral_inj_algHom_of_fg K A
    obtain ⟨m, g, hg, hgInt⟩ := exists_integral_inj_algHom_of_fg K B
    have hA := ringKrullDim_eq_of_normalizingHom f hf hfInt
    have hB := ringKrullDim_eq_of_normalizingHom g hg hgInt
    let P := MvPolynomial (Fin n) K
    let Q := MvPolynomial (Fin m) K
    let map := (Algebra.TensorProduct.map f g).toRingHom
    let : Algebra (P ⊗[K] Q) (A ⊗[K] B) := map.toAlgebra
    let : Algebra.IsIntegral (P ⊗[K] Q) (A ⊗[K] B) := ⟨tensorProduct_map_isIntegral f g hfInt hgInt⟩
    refine (ringKrullDim_le_of_integral_algebra (P ⊗[K] Q) (A ⊗[K] B)).trans_eq ?_
    rw [hA, hB, ringKrullDim_eq_of_ringEquiv (MvPolynomial.tensorEquivSum K (Fin n) (Fin m) K).toRingEquiv]
    simp [Nat.card_eq_fintype_card, Fintype.card_sum]

end QtSelection.Geometry.Punctual
