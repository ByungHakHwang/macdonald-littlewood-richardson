import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Reduced tensor products over an algebraically closed field

The rational points of a reduced finite-type algebra separate its elements.
Using coordinates in a vector-space basis of the second factor, the same
evaluations detect elements of the tensor product.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry

variable {K A B : Type*} [Field K] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

/-- A function in a reduced finite-type algebra over an algebraically closed
field vanishes if it vanishes at every rational point. -/
theorem eq_zero_of_forall_algHom_eq_zero [Algebra.FiniteType K A] [IsReduced A] {a : A}
    (h : ∀ e : A →ₐ[K] K, e a = 0) : a = 0 := by
  let jacobson : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K)
  have hBot : (⊥ : Ideal A).jacobson = ⊥ := jacobson.out Ideal.isRadical_bot
  apply Ideal.mem_bot.mp
  rw [← hBot, Ideal.jacobson_bot, Ring.jacobson_eq_sInf_isMaximal]
  apply Ideal.mem_sInf.mpr
  intro m hm
  let : m.IsMaximal := hm
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  let : Module.Finite K (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  let e : K ≃ₐ[K] A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId K _)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  have he : e.symm (Ideal.Quotient.mkₐ K m a) = 0 := h (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K m))
  exact Ideal.Quotient.eq_zero_iff_mem.mp (e.symm.injective (he.trans (map_zero e.symm).symm))

/-- The tensor product of a reduced finite-type algebra and any reduced
algebra over an algebraically closed field is reduced. -/
theorem isReduced_tensorProduct_of_finiteType [Algebra.FiniteType K A] [IsReduced A] [IsReduced B] :
    IsReduced (A ⊗[K] B) := by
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
  constructor
  intro z hz
  apply repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  apply eq_zero_of_forall_algHom_eq_zero (K := K)
  intro e
  have hEval : ev e z = 0 := (hz.map (ev e)).eq_zero
  rw [hCoord, hEval, map_zero, Finsupp.zero_apply]

end QtSelection.Geometry
