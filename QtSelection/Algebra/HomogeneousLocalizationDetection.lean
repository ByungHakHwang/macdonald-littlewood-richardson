module

public import QtSelection.Algebra.GradedLinearPart

/-!
# Detection of homogeneous module elements by localization
-/

public section

open DirectSum

namespace QtSelection.Algebra

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
  (ringGrade : ℕ → AddSubmonoid R) (moduleGrade : ℕ → AddSubmonoid M)
  [Decomposition ringGrade] [Decomposition moduleGrade] [SetLike.GradedSMul ringGrade moduleGrade]

/-- For a homogeneous module element, the component of its scalar product
in its original degree comes from the degree-zero scalar. -/
theorem component_smul_of_homogeneous_input {a : R} {x : M} {j : ℕ} (hx : x ∈ moduleGrade j) :
    (decompose moduleGrade (a • x) j : M) = (decompose ringGrade a 0 : R) • x := by
  classical
  let S := (decompose ringGrade a).support
  conv_lhs =>
    rw [← DirectSum.sum_support_decompose ringGrade a, Finset.sum_smul,
      DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoid.coe_finsetSum]
  have h (i : ℕ) : (decompose moduleGrade ((decompose ringGrade a i : R) • x) j : M) =
      if i = 0 then (decompose ringGrade a 0 : R) • x else 0 := by
    have hi : (decompose ringGrade a i : R) • x ∈ moduleGrade (i + j) :=
      SetLike.GradedSMul.smul_mem (decompose ringGrade a i).2 hx
    by_cases hi0 : i = 0
    · subst i
      rw [ite_eq_left rfl]
      exact DirectSum.decompose_of_mem_same moduleGrade (by simpa only [zero_add] using hi)
    · rw [ite_eq_right hi0]
      exact DirectSum.decompose_of_mem_ne moduleGrade hi (by omega)
  rw [Finset.sum_congr rfl (fun i _ ↦ h i), Finset.sum_ite_eq']
  by_cases h0 : 0 ∈ S
  · rw [ite_eq_left h0]
  · rw [ite_eq_right h0]
    have hh : decompose ringGrade a 0 = 0 := DFinsupp.notMem_support_iff.mp h0
    rw [hh, ZeroMemClass.coe_zero, zero_smul]

/-- A graded submodule is saturated on homogeneous elements under
multiplication by scalars whose constant component is a unit. -/
theorem mem_of_smul_mem_of_gradeZero_isUnit (W : Submodule R M)
    (hW : ∀ x ∈ W, ∀ i, (decompose moduleGrade x i : M) ∈ W)
    {a : R} {x : M} {j : ℕ} (hx : x ∈ moduleGrade j)
    (hu : IsUnit (decompose ringGrade a 0 : R)) (h : a • x ∈ W) : x ∈ W := by
  have h' := hW (a • x) h j
  rw [component_smul_of_homogeneous_input ringGrade moduleGrade hx] at h'
  obtain ⟨u, hu⟩ := hu
  rw [← hu] at h'
  have hh := W.smul_mem (↑u⁻¹ : R) h'
  simpa only [smul_smul, Units.inv_mul, one_smul] using hh

end QtSelection.Algebra
