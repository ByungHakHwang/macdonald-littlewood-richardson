module

public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Spans of homogeneous elements
-/

@[expose] public section

open DirectSum

namespace QtSelection.Algebra

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  (ringGrade : ℕ → AddSubmonoid A) [GradedRing ringGrade]
  (moduleGrade : ℕ → AddSubmonoid M) [Decomposition moduleGrade]
  [SetLike.GradedSMul ringGrade moduleGrade]

include ringGrade in
private theorem homogeneousElement_scalar_component_mem (L : Submodule A M) (a : A)
    {x : M} (hx : x ∈ L) (hh : SetLike.IsHomogeneousElem moduleGrade x) (k : ℕ) :
    (decompose moduleGrade (a • x) k : M) ∈ L := by
  classical
  obtain ⟨j, hj⟩ := hh
  rw [← DirectSum.sum_support_decompose ringGrade a, Finset.sum_smul, decompose_sum,
    DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  apply L.sum_mem
  intro d _
  have hdx : ((decompose ringGrade a d : A) • x) ∈ moduleGrade (d + j) :=
    SetLike.GradedSMul.smul_mem (decompose ringGrade a d).2 hj
  by_cases hd : d + j = k
  · subst k
    rw [decompose_of_mem_same _ hdx]
    exact L.smul_mem _ hx
  · rw [decompose_of_mem_ne _ hdx hd]
    exact L.zero_mem

include ringGrade in
/-- The span of homogeneous generators is stable under projections to the
graded components of the ambient module. -/
theorem span_isHomogeneous_of_generators (s : Set M)
    (hs : ∀ x ∈ s, SetLike.IsHomogeneousElem moduleGrade x) :
    SetLike.IsHomogeneous moduleGrade (Submodule.span A s) := by
  rintro d x hx
  rw [Finsupp.span_eq_range_linearCombination, LinearMap.mem_range] at hx
  obtain ⟨r, rfl⟩ := hx
  rw [Finsupp.linearCombination_apply, Finsupp.sum, decompose_sum, DFinsupp.finsetSum_apply,
    AddSubmonoidClass.coe_finsetSum]
  exact (Submodule.span A s).sum_mem fun z _ ↦
    homogeneousElement_scalar_component_mem ringGrade moduleGrade _ _ (Submodule.subset_span z.2)
      (hs _ z.2) d

end QtSelection.Algebra
