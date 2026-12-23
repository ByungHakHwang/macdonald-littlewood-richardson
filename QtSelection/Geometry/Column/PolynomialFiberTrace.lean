import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Trace under specialization of a polynomial parameter

An endomorphism of a finite free algebra over `K[t]` specializes to the
quotient at each parameter value. The trace on that quotient is the
evaluation of the polynomial trace.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Column

variable {K : Type*} [Field K]

private theorem trace_restrictScalars_parameterQuotient (t : K) {W : Type*}
    [AddCommGroup W] [Module K W]
    [Module (Polynomial K ⧸ Ideal.span {Polynomial.X - Polynomial.C t}) W]
    [IsScalarTower K (Polynomial K ⧸ Ideal.span {Polynomial.X - Polynomial.C t}) W]
    [Module.Free (Polynomial K ⧸ Ideal.span {Polynomial.X - Polynomial.C t}) W]
    [Module.Finite (Polynomial K ⧸ Ideal.span {Polynomial.X - Polynomial.C t}) W]
    (g : Module.End (Polynomial K ⧸ Ideal.span {Polynomial.X - Polynomial.C t}) W) :
    LinearMap.trace K W (g.restrictScalars K) =
      Polynomial.quotientSpanXSubCAlgEquiv t
        (LinearMap.trace (Polynomial K ⧸ Ideal.span {Polynomial.X - Polynomial.C t}) W g) := by
  classical
  let I : Ideal (Polynomial K) := Ideal.span {Polynomial.X - Polynomial.C t}
  let B := Polynomial K ⧸ I
  let E : B ≃ₐ[K] K := Polynomial.quotientSpanXSubCAlgEquiv t
  let ι := Module.Free.ChooseBasisIndex B W
  let _ : Fintype ι := Fintype.ofFinite ι
  let bB : Module.Basis Unit K B := (Module.Basis.singleton Unit K).map E.symm.toLinearEquiv
  let bW := Module.Free.chooseBasis B W
  have hrepr (x : B) : bB.repr x () = E x := by
    simp [bB]
  rw [LinearMap.trace_eq_matrix_trace K (bB.smulTower bW), LinearMap.trace_eq_matrix_trace B bW]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Fintype.sum_prod_type, map_sum]
  rw [Fintype.sum_unique]
  apply Finset.sum_congr rfl
  intro i _
  rw [Module.Basis.smulTower_repr_mk, hrepr, Module.Basis.smulTower_apply]
  have hB : bB () = 1 := by simp [bB]
  rw [hB, one_smul]
  rfl

variable {A : Type*} [CommRing A] [Algebra (Polynomial K) A] [Algebra K A]
variable [IsScalarTower K (Polynomial K) A] [Module.Free (Polynomial K) A]
variable [Module.Finite (Polynomial K) A]

/-- If the endomorphism on the quotient agrees with an endomorphism over
the polynomial ring, its trace is the specialization of the polynomial trace. -/
theorem trace_polynomialFiber_of_commutes (t : K)
    (J : Ideal A)
    (hJ : J = (Ideal.span {Polynomial.X - Polynomial.C t}).map (algebraMap (Polynomial K) A))
    (f : Module.End (Polynomial K) A) (g : Module.End K (A ⧸ J))
    (hg : ∀ a, g (Ideal.Quotient.mk J a) = Ideal.Quotient.mk J (f a)) :
    LinearMap.trace K (A ⧸ J) g = (LinearMap.trace (Polynomial K) A f).eval t := by
  subst J
  let I : Ideal (Polynomial K) := Ideal.span {Polynomial.X - Polynomial.C t}
  let P := Polynomial K
  let B := P ⧸ I
  let e₁ := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A I).restrictScalars K
  let e₂ := (Algebra.TensorProduct.comm P A B).restrictScalars K
  let E := (e₁.trans e₂).toLinearEquiv
  have hmk (a : A) :
      E (Ideal.Quotient.mk (I.map (algebraMap P A)) a) = (1 : B) ⊗ₜ[P] a := by
    change e₂ (e₁ (Ideal.Quotient.mk (I.map (algebraMap P A)) a)) = _
    change Algebra.TensorProduct.comm P A B
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A I
        (Ideal.Quotient.mk (I.map (algebraMap P A)) a)) = _
    rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk, Algebra.TensorProduct.comm_tmul]
  have hconj : E.conj g = (f.baseChange B).restrictScalars K := by
    apply LinearMap.ext
    intro b
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (E.symm b)
    have hb := congrArg E ha
    rw [E.apply_symm_apply, hmk] at hb
    change E (g (E.symm b)) = (f.baseChange B) b
    rw [← ha, hg, hmk, ← hb, LinearMap.baseChange_tmul]
  rw [← LinearMap.trace_conj' g E, hconj, trace_restrictScalars_parameterQuotient t,
    LinearMap.trace_baseChange]
  rfl

end QtSelection.Geometry.Column
