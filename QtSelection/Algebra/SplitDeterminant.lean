import Mathlib.LinearAlgebra.Determinant

/-!
# Determinants of split exact sequences
-/

noncomputable section

namespace QtSelection.Algebra

open LinearMap Module

variable {R K M Q : Type*} [CommRing R]
  [AddCommGroup K] [AddCommGroup M] [AddCommGroup Q]
  [Module R K] [Module R M] [Module R Q]

/-- The determinant of a map preserving the first summand is the product
of its determinants on that summand and on the quotient. -/
theorem det_upperBlock {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (bK : Basis ι R K) (bQ : Basis κ R Q) (F : K × Q →ₗ[R] K × Q)
    (a : K →ₗ[R] K) (d : Q →ₗ[R] Q)
    (hK : ∀ x, F (x, 0) = (a x, 0)) (hQ : ∀ x, (F x).2 = d x.2) :
    F.det = a.det * d.det := by
  let c : Q →ₗ[R] K := LinearMap.fst R K Q ∘ₗ F ∘ₗ LinearMap.inr R K Q
  have hM : toMatrix (bK.prod bQ) (bK.prod bQ) F =
      Matrix.fromBlocks (toMatrix bK bK a) (toMatrix bQ bK c) 0 (toMatrix bQ bQ d) := by
    ext i j
    cases i <;> cases j <;>
      simp [LinearMap.toMatrix_apply, Basis.prod_apply, c, hK, hQ]
  rw [← LinearMap.det_toMatrix (bK.prod bQ), hM, Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]

/-- Two splittings of the same injection and projection differ by a
determinant-one transition on the split module. -/
theorem det_splitTransition {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (bK : Basis ι R K) (bQ : Basis κ R Q) (e e' : M ≃ₗ[R] K × Q)
    (hi : ∀ x, e.symm (x, 0) = e'.symm (x, 0))
    (hp : ∀ x, (e x).2 = (e' x).2) :
    (e.symm.trans e').toLinearMap.det = 1 := by
  let F := (e.symm.trans e').toLinearMap
  have hK (x : K) : F (x, 0) = ((LinearMap.id : K →ₗ[R] K) x, 0) := by
    change e' (e.symm (x, 0)) = (x, 0)
    rw [hi, e'.apply_symm_apply]
  have hQ (x : K × Q) : (F x).2 = (LinearMap.id : Q →ₗ[R] Q) x.2 := by
    change (e' (e.symm x)).2 = x.2
    rw [← hp, e.apply_symm_apply]
  rw [det_upperBlock bK bQ F LinearMap.id LinearMap.id hK hQ,
    LinearMap.det_id, LinearMap.det_id, mul_one]

end QtSelection.Algebra
