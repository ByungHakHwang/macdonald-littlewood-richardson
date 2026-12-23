import Mathlib.RingTheory.Discriminant

/-!
# The discriminant in evaluation coordinates

An invertible evaluation matrix identifies a finite free algebra with a product
of copies of its coefficient ring. In these coordinates the trace is the sum
of the evaluations.
-/

open scoped Matrix

namespace QtSelection.Geometry.DeterminantLaw

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [Fintype ι] [DecidableEq ι]

private theorem trace_fun_eq_sum (a : ι → R) :
    Algebra.trace R (ι → R) a = ∑ i, a i := by
  rw [Algebra.trace_eq_matrix_trace (Pi.basisFun R ι), Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  change Algebra.leftMulMatrix (Pi.basisFun R ι) a i i = a i
  rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr]
  change a i * (Pi.basisFun R ι) i i = a i
  simp [Pi.basisFun_apply]

/-- A unit evaluation determinant gives the trace discriminant as the square
of that determinant. -/
theorem discr_eq_eval_det_sq_of_isUnit (b : Module.Basis ι R A) (g : ι → A →ₐ[R] R)
    (h : IsUnit (Matrix.of (fun i j ↦ g i (b j))).det) :
    Algebra.discr R b = (Matrix.of (fun i j ↦ g i (b j))).det ^ 2 := by
  let F : A →ₐ[R] (ι → R) := AlgHom.pi g
  let M : Matrix ι ι R := Matrix.of (fun i j ↦ g i (b j))
  have hM : LinearMap.toMatrix b (Pi.basisFun R ι) F.toLinearMap = M := by
    ext i j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]
    rfl
  let E : A ≃ₗ[R] (ι → R) := Matrix.toLinOfInv b (Pi.basisFun R ι)
    (M.mul_nonsing_inv h) (M.nonsing_inv_mul h)
  have hE : E.toLinearMap = F.toLinearMap := by
    change M.toLin b (Pi.basisFun R ι) = F.toLinearMap
    rw [← hM, Matrix.toLin_toMatrix]
  have hF : Function.Bijective F := by
    change Function.Bijective (F.toLinearMap : A → ι → R)
    rw [← hE]
    exact E.bijective
  let e := AlgEquiv.ofBijective F hF
  have htrace (a : A) : Algebra.trace R A a = ∑ i, g i a := by
    rw [← Algebra.trace_eq_of_algEquiv e, trace_fun_eq_sum]
    rfl
  have hpair : Algebra.traceMatrix R b = Mᵀ * M := by
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, htrace, Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun k _ ↦ map_mul (g k) _ _)
  change Algebra.discr R b = M.det ^ 2
  rw [Algebra.discr_def, hpair, Matrix.det_mul, Matrix.det_transpose, pow_two]

end QtSelection.Geometry.DeterminantLaw
