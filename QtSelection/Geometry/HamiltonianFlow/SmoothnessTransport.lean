import QtSelection.Geometry.HamiltonianFlow.SmoothnessTransportJacobian
import QtSelection.Geometry.HamiltonianFlow.SmoothnessTransportPolynomial
import QtSelection.Geometry.HamiltonianFlow.SmoothnessTransportRank
import QtSelection.Geometry.HamiltonianFlow.SmoothnessTransportTangent

/-!
# Algebraic smoothness from differentiable equation germs

A two-sided differentiable transformation of polynomial equation germs
transports the dimension of their tangent kernels. A local dimension lower
bound then proves algebraic smoothness of the source affine scheme.
-/

noncomputable section

open scoped Topology Matrix

namespace QtSelection.Geometry.HamiltonianFlow

universe u w

variable {K σ : Type u} [NontriviallyNormedField K]

/-- Evaluating at the coordinates of a rational point agrees with the corresponding ring map. -/
theorem eval_rationalPoint_eq (I : Ideal (MvPolynomial σ K))
    (e : (MvPolynomial σ K ⧸ I) →ₐ[K] K) (p : MvPolynomial σ K) :
    MvPolynomial.eval (fun i ↦ e (Ideal.Quotient.mk I (MvPolynomial.X i))) p =
      e (Ideal.Quotient.mk I p) := by
  have h := MvPolynomial.ringHom_ext
    (f := MvPolynomial.eval (fun i ↦ e (Ideal.Quotient.mk I (MvPolynomial.X i))))
    (g := e.toRingHom.comp (Ideal.Quotient.mk I))
    (fun r ↦ by rw [MvPolynomial.eval_C]; exact (e.commutes r).symm)
    (fun i ↦ MvPolynomial.eval_X i)
  exact DFunLike.congr_fun h p

variable [Fintype σ] {J : Type w} [Fintype J]

/-- A finite polynomial equation list gives algebraic smoothness at a
rational point when its tangent kernel dimension is bounded by the
scheme's local dimension from below. -/
theorem isSmoothAt_of_polynomialTangentFinrank_le_localDimension
    (I : Ideal (MvPolynomial σ K)) (e : (MvPolynomial σ K ⧸ I) →ₐ[K] K)
    (p : J → MvPolynomial σ K) (hp : ∀ j, p j ∈ I) :
    let x : σ → K := fun i ↦ e (Ideal.Quotient.mk I (MvPolynomial.X i))
    letI : (RingHom.ker e.toRingHom).IsPrime := RingHom.ker_isPrime e.toRingHom
    (Module.finrank K (polynomialJacobianDerivative p x).toLinearMap.ker : WithBot ℕ∞) ≤
        ringKrullDim (Localization.AtPrime (RingHom.ker e.toRingHom)) →
      Algebra.IsSmoothAt K (RingHom.ker e.toRingHom) := by
  classical
  intro x hDim
  let A : Matrix J σ K := Matrix.of fun j i ↦ MvPolynomial.eval x ((p j).pderiv i)
  have hA : A.mulVecLin = (polynomialJacobianDerivative p x).toLinearMap := by
    apply LinearMap.ext
    intro v
    funext j
    change A.mulVec v j = polynomialJacobianDerivative p x v j
    rw [polynomialJacobianDerivative_apply]
    rfl
  have hrank := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + _ = _ at hrank
  rw [hA, Module.finrank_pi] at hrank
  have hCount : Nat.card σ - Nat.card (Fin A.rank) =
      Module.finrank K (polynomialJacobianDerivative p x).toLinearMap.ker := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  obtain ⟨b, a, hMinor⟩ := exists_rank_minor A
  have hDet : (Matrix.of fun i j ↦ e (Ideal.Quotient.mk I
      ((p (b j)).pderiv (a i)))).det ≠ 0 := by
    have hMatrix : (A.submatrix b a)ᵀ =
        Matrix.of fun i j ↦ e (Ideal.Quotient.mk I ((p (b j)).pderiv (a i))) := by
      ext i j
      exact eval_rationalPoint_eq I e _
    rw [← hMatrix, Matrix.det_transpose]
    exact hMinor
  apply isSmoothAt_of_jacobian_minor_and_localDimension I e (p ∘ b) a
    (fun j ↦ hp (b j)) hDet
  rwa [hCount]

end QtSelection.Geometry.HamiltonianFlow
