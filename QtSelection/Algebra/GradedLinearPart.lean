module

public import Mathlib.Algebra.Module.GradedModule

/-!
# The degree-preserving part of a linear map
-/

public section

noncomputable section

open DirectSum

namespace QtSelection.Algebra

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]
  (ringGrade : ℕ → AddSubmonoid R) (sourceGrade : ℕ → AddSubmonoid M) (targetGrade : ℕ → AddSubmonoid N)
  [Decomposition ringGrade] [Decomposition sourceGrade] [Decomposition targetGrade]
  [SetLike.GradedSMul ringGrade sourceGrade] [SetLike.GradedSMul ringGrade targetGrade]

private def gradeProjection (grade : ℕ → AddSubmonoid N) [Decomposition grade] (j : ℕ) : N →+ N :=
  (grade j).subtype.comp ((DFinsupp.evalAddMonoidHom j).comp (decomposeAddEquiv grade).toAddMonoidHom)

/-- A degree-preserving map commutes with extraction of each homogeneous component. -/
theorem map_component_of_preserves_grade (f : M →ₗ[R] N)
    (hf : ∀ j x, x ∈ sourceGrade j → f x ∈ targetGrade j) (j : ℕ) (x : M) :
    f (decompose sourceGrade x j : M) = (decompose targetGrade (f x) j : N) := by
  classical
  let S := (decompose sourceGrade x).support
  have hx : f x = ∑ i ∈ S, f (decompose sourceGrade x i : M) := by
    rw [← map_sum, DirectSum.sum_support_decompose]
  change f (decompose sourceGrade x j : M) = gradeProjection targetGrade j (f x)
  rw [hx, map_sum]
  have h (i : ℕ) : gradeProjection targetGrade j (f (decompose sourceGrade x i : M)) =
      if i = j then f (decompose sourceGrade x j : M) else 0 := by
    have hi := hf i _ (decompose sourceGrade x i).2
    by_cases hij : i = j
    · subst i
      rw [ite_eq_left rfl]
      exact DirectSum.decompose_of_mem_same targetGrade hi
    · rw [ite_eq_right hij]
      exact DirectSum.decompose_of_mem_ne targetGrade hi hij
  rw [Finset.sum_congr rfl (fun i _ ↦ h i), Finset.sum_ite_eq']
  by_cases hj : j ∈ S
  · rw [ite_eq_left hj]
  · rw [ite_eq_right hj]
    have hj' : decompose sourceGrade x j = 0 := DFinsupp.notMem_support_iff.mp hj
    rw [hj', ZeroMemClass.coe_zero, map_zero]

end QtSelection.Algebra
