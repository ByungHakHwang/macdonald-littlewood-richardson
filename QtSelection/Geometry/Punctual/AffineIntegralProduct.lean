import QtSelection.Geometry.Punctual.AffineProductDimension
import QtSelection.Geometry.ReducedTensorProduct
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.FiniteStability

/-!
# Domains and dimensions of affine products over an algebraically closed field

One rational point can detect chosen nonzero coefficients of both tensors
simultaneously. Noether normalization gives the dimension by counting the
polynomial variables in the two factors.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Punctual

universe u

/-- The tensor product of two domains over an algebraically closed field
is a domain if the first algebra is of finite type. -/
theorem isDomain_tensorProduct_of_finiteType (K A B : Type*) [Field K] [IsAlgClosed K]
    [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Algebra K A] [Algebra K B]
    [Algebra.FiniteType K A] : IsDomain (A ⊗[K] B) := by
  classical
  let b := Module.Free.chooseBasis K B
  let repr := TensorProduct.equivFinsuppOfBasisRight (M := A) b
  let ev (e : A →ₐ[K] K) : A ⊗[K] B →ₐ[K] B :=
    (Algebra.TensorProduct.lid K B).toAlgHom.comp (Algebra.TensorProduct.map e (AlgHom.id K B))
  have hCoord (e : A →ₐ[K] K) (i : Module.Free.ChooseBasisIndex K B) (z : A ⊗[K] B) :
      e (repr z i) = b.repr (ev e z) i := by
    induction z using TensorProduct.inductionOn with
    | tmul a c => simp [repr, ev, mul_comm]
    | add z w hz hw => simp [map_add, hz, hw]
  have hCoefficient (z : A ⊗[K] B) (hz : z ≠ 0) :
      ∃ i, repr z i ≠ 0 := by
    by_contra! h
    apply hz
    apply repr.injective
    ext i
    simpa using h i
  obtain ⟨e₀, -⟩ : ∃ e : A →ₐ[K] K, e 1 ≠ 0 := by
    by_contra! h
    exact one_ne_zero (Geometry.eq_zero_of_forall_algHom_eq_zero (K := K) h)
  let : Nontrivial (A ⊗[K] B) := (ev e₀).toRingHom.domain_nontrivial
  let : NoZeroDivisors (A ⊗[K] B) := by
    constructor
    intro x y hxy
    contrapose! hxy
    obtain ⟨i, hi⟩ := hCoefficient x hxy.1
    obtain ⟨j, hj⟩ := hCoefficient y hxy.2
    obtain ⟨e, he⟩ : ∃ e : A →ₐ[K] K, e (repr x i * repr y j) ≠ 0 := by
      by_contra! h
      exact mul_ne_zero hi hj (Geometry.eq_zero_of_forall_algHom_eq_zero (K := K) h)
    intro h
    apply he
    rw [map_mul, hCoord, hCoord]
    rcases mul_eq_zero.mp (by simpa only [map_mul, map_zero] using congrArg (ev e) h) with h | h
    · simp [h]
    · simp [h]
  exact NoZeroDivisors.to_isDomain _

/-- The dimensions of two affine domains over an algebraically closed
field add under products. -/
theorem ringKrullDim_tensorProduct_eq (K A B : Type u) [Field K] [IsAlgClosed K]
    [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Algebra K A] [Algebra K B]
    [Algebra.FiniteType K A] [Algebra.FiniteType K B] :
    ringKrullDim (A ⊗[K] B) = ringKrullDim A + ringKrullDim B := by
  let : IsDomain (A ⊗[K] B) := isDomain_tensorProduct_of_finiteType K A B
  apply le_antisymm ringKrullDim_tensorProduct_le
  obtain ⟨n, f, hf, hfInt⟩ := exists_integral_inj_algHom_of_fg K A
  obtain ⟨m, g, hg, hgInt⟩ := exists_integral_inj_algHom_of_fg K B
  let Q := MvPolynomial (Fin m) K
  have hNormalize {R : Type u} [CommRing R] [Algebra K R] {d : ℕ}
      (f' : MvPolynomial (Fin d) K →ₐ[K] R) (hInj : Function.Injective f')
      (hInt : f'.IsIntegral) : ringKrullDim R = d := by
    let C := MvPolynomial (Fin d) K
    let : Algebra C R := f'.toRingHom.toAlgebra
    let : FaithfulSMul C R := (faithfulSMul_iff_algebraMap_injective C R).mpr hInj
    let : Algebra.IsIntegral C R := ⟨hInt⟩
    rw [ringKrullDim_eq_of_integral_algebra C R]
    simp [C, Nat.card_eq_fintype_card]
  have hF : Function.Injective (Algebra.TensorProduct.map f g) := by
    have h₁ := Module.Flat.rTensor_preserves_injective_linearMap (M := Q) f.toLinearMap hf
    have h₂ := Module.Flat.lTensor_preserves_injective_linearMap (M := A) g.toLinearMap hg
    have hEq : (Algebra.TensorProduct.map f g).toLinearMap =
        (g.toLinearMap.lTensor A).comp (f.toLinearMap.rTensor Q) := by
      ext x y
      simp
    change Function.Injective ((Algebra.TensorProduct.map f g).toLinearMap)
    rw [hEq]
    exact h₂.comp h₁
  let e := MvPolynomial.tensorEquivSum K (Fin n) (Fin m) K
  let t := (Algebra.TensorProduct.map f g).comp e.symm.toAlgHom
  have hTrdeg := trdeg_le_of_injective t (hF.comp e.symm.injective)
  have hPoly : Algebra.trdeg K (MvPolynomial (Fin n ⊕ Fin m) K) = (n + m : ℕ) := by
    simp [Fintype.card_sum]
  rw [hPoly] at hTrdeg
  rw [hNormalize f hf hfInt, hNormalize g hg hgInt, ← Nat.cast_add]
  let : Algebra.FiniteType K (A ⊗[K] B) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  obtain ⟨d, hd, hd'⟩ := exists_ringKrullDim_eq_and_trdeg_eq_nat K (A ⊗[K] B)
  rw [hd]
  change ((n + m : ℕ) : Cardinal) ≤ Algebra.trdeg K (A ⊗[K] B) at hTrdeg
  rw [hd'] at hTrdeg
  exact_mod_cast hTrdeg

end QtSelection.Geometry.Punctual
