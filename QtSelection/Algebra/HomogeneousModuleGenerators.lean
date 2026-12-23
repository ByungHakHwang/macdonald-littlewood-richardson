module

public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Homogeneous generators of a finite module
-/

@[expose] public section

open DirectSum

namespace QtSelection.Algebra

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [DecidableEq ι] (grade : ι → AddSubmonoid M) [Decomposition grade]

/-- Refining an arbitrary finite generating set by its homogeneous
components gives a finite generating set of homogeneous elements. -/
theorem exists_finset_span_eq_top_and_homogeneous [Module.Finite R M] :
    ∃ s : Finset M, Submodule.span R (s : Set M) = ⊤ ∧
      ∀ x ∈ s, ∃ i, x ∈ grade i := by
  classical
  obtain ⟨F, hF⟩ := Module.Finite.fg_top (R := R) (M := M)
  let I := Σ x : F, (decompose grade x.1).support
  let g (j : I) : M := decompose grade j.1.1 j.2.1
  refine ⟨Finset.univ.image g, ?_, ?_⟩
  · rw [← top_le_iff, ← hF, Submodule.span_le]
    intro x hx
    rw [← DirectSum.sum_support_decompose grade x]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.subset_span
      (Finset.mem_image.mpr ⟨⟨⟨x, hx⟩, i, hi⟩, Finset.mem_univ _, rfl⟩)
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨j.2.1, (decompose grade j.1.1 j.2.1).2⟩

end QtSelection.Algebra
