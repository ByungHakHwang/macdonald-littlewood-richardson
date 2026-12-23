module

public import QtSelection.Algebra.HomogeneousLocalizationDetection
public import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# Detection of graded isomorphisms by localization
-/

public section

open DirectSum

namespace QtSelection.Algebra

variable {R M N M' N' : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup M'] [AddCommGroup N'] [Module R M] [Module R N] [Module R M'] [Module R N']
  (ringGrade : ℕ → AddSubmonoid R) (sourceGrade : ℕ → AddSubmonoid M) (targetGrade : ℕ → AddSubmonoid N)
  [Decomposition ringGrade] [Decomposition sourceGrade] [Decomposition targetGrade]
  [SetLike.GradedSMul ringGrade sourceGrade] [SetLike.GradedSMul ringGrade targetGrade]

variable (S : Submonoid R) (lM : M →ₗ[R] M') (lN : N →ₗ[R] N')
  [IsLocalizedModule S lM] [IsLocalizedModule S lN]
  (hS : ∀ s : S, IsUnit (decompose ringGrade (s : R) 0 : R))
  (f : M →ₗ[R] N) (hf : ∀ d x, x ∈ sourceGrade d → f x ∈ targetGrade d)

include hS hf

omit [SetLike.GradedSMul ringGrade targetGrade] in
private theorem localizedMap_injective_of_unit_gradeZero
    (hi : Function.Injective (IsLocalizedModule.map S lM lN f)) :
    Function.Injective f := by
  classical
  rw [← LinearMap.ker_eq_bot]
  apply le_antisymm _ bot_le
  intro x hx
  have hx0 : f x = 0 := LinearMap.mem_ker.mp hx
  rw [← DirectSum.sum_support_decompose sourceGrade x]
  apply Submodule.sum_mem
  intro d _
  let y : M := decompose sourceGrade x d
  have hy : y ∈ sourceGrade d := (decompose sourceGrade x d).2
  have hfy : f y = 0 := by
    change f (decompose sourceGrade x d : M) = 0
    rw [map_component_of_preserves_grade sourceGrade targetGrade f hf d x, hx0]
    simp
  have hl : lM y = lM 0 := by
    apply hi
    rw [IsLocalizedModule.map_apply, IsLocalizedModule.map_apply, hfy, map_zero f]
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_iff_exists S lM).mp hl
  apply mem_of_smul_mem_of_gradeZero_isUnit ringGrade sourceGrade (⊥ : Submodule R M)
    (fun z hz i ↦ by
      have hz0 : z = 0 := (Submodule.mem_bot R).mp hz
      simp [hz0]) hy (hS s)
  simpa only [Submonoid.smul_def, smul_zero, Submodule.mem_bot] using hs

omit [SetLike.GradedSMul ringGrade sourceGrade] in
private theorem localizedMap_surjective_of_unit_gradeZero
    (hs : Function.Surjective (IsLocalizedModule.map S lM lN f)) :
    Function.Surjective f := by
  classical
  rw [← LinearMap.range_eq_top]
  apply le_antisymm le_top
  intro y _
  have hRange : ∀ x ∈ LinearMap.range f, ∀ d, (decompose targetGrade x d : N) ∈ LinearMap.range f := by
    rintro x ⟨z, rfl⟩ d
    exact ⟨(decompose sourceGrade z d : M),
      map_component_of_preserves_grade sourceGrade targetGrade f hf d z⟩
  rw [← DirectSum.sum_support_decompose targetGrade y]
  apply Submodule.sum_mem
  intro d _
  let z : N := decompose targetGrade y d
  have hz : z ∈ targetGrade d := (decompose targetGrade y d).2
  obtain ⟨u, hu⟩ := hs (lN z)
  obtain ⟨⟨x, s⟩, hsx⟩ := IsLocalizedModule.surj S lM u
  have hEq : lN ((s : R) • z) = lN (f x) := by
    have h := congrArg (IsLocalizedModule.map S lM lN f) hsx
    change (IsLocalizedModule.map S lM lN f) ((s : R) • u) =
      (IsLocalizedModule.map S lM lN f) (lM x) at h
    rw [map_smul, hu, IsLocalizedModule.map_apply] at h
    rw [map_smul]
    exact h
  obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_iff_exists S lN).mp hEq
  apply mem_of_smul_mem_of_gradeZero_isUnit ringGrade targetGrade (LinearMap.range f)
    hRange hz (hS (t * s))
  refine ⟨(t : R) • x, ?_⟩
  rw [map_smul]
  simpa only [Submonoid.smul_def, Submonoid.coe_mul, mul_smul] using ht.symm

/-- A degree-preserving map is bijective if it becomes bijective after
localizing at scalars with invertible degree-zero component. -/
theorem bijective_of_localizedMap_of_unit_gradeZero
    (h : Function.Bijective (IsLocalizedModule.map S lM lN f)) :
    Function.Bijective f :=
  ⟨localizedMap_injective_of_unit_gradeZero ringGrade sourceGrade targetGrade S lM lN hS f hf h.1,
    localizedMap_surjective_of_unit_gradeZero ringGrade sourceGrade targetGrade S lM lN hS f hf h.2⟩

end QtSelection.Algebra
