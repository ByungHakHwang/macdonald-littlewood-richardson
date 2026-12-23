module

public import QtSelection.Algebra.GradedSubmodule
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Truncation of a graded module in high degrees
-/

public section

noncomputable section

open DirectSum

namespace QtSelection.Algebra

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  (ringGrade : ℕ → AddSubmonoid R) (moduleGrade : ℕ → AddSubmonoid M)
  [Decomposition ringGrade] [Decomposition moduleGrade] [SetLike.GradedSMul ringGrade moduleGrade]

/-- The graded truncation consists of elements with no component below the cutoff. -/
@[expose]
def gradedModuleTruncation (d₀ : ℕ) : Submodule R M where
  carrier := {x | ∀ d < d₀, decompose moduleGrade x d = 0}
  zero_mem' d _ := by rw [DirectSum.decompose_zero, DFinsupp.zero_apply]
  add_mem' {x y} hx hy d hd := by
    rw [DirectSum.decompose_add, DFinsupp.add_apply, hx d hd, hy d hd, add_zero]
  smul_mem' a x hx d hd := by
    classical
    rw [← DirectSum.sum_support_decompose ringGrade a, Finset.sum_smul,
      DirectSum.decompose_sum, DFinsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [← DirectSum.sum_support_decompose moduleGrade x, Finset.smul_sum,
      DirectSum.decompose_sum, DFinsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have hJ : d₀ ≤ j := by
      by_contra! hl
      exact (DFinsupp.notMem_support_iff.mpr (hx j hl)) hj
    have hMem : (decompose ringGrade a i : R) • (decompose moduleGrade x j : M) ∈ moduleGrade (i + j) :=
      SetLike.GradedSMul.smul_mem (decompose ringGrade a i).2 (decompose moduleGrade x j).2
    exact Subtype.ext (DirectSum.decompose_of_mem_ne moduleGrade hMem (by omega))

variable (d₀ : ℕ)

local notation "W" => gradedModuleTruncation ringGrade moduleGrade d₀

@[simp]
theorem mem_gradedModuleTruncation {x : M} :
    x ∈ W ↔ ∀ d < d₀, decompose moduleGrade x d = 0 :=
  Iff.rfl

/-- Every homogeneous element of large enough degree belongs to the truncation. -/
theorem mem_gradedModuleTruncation_of_degree_le {d : ℕ} {x : M}
    (hd : d₀ ≤ d) (hx : x ∈ moduleGrade d) : x ∈ W := by
  intro j hj
  exact Subtype.ext (DirectSum.decompose_of_mem_ne moduleGrade hx (by omega))

private theorem component_mem_gradedModuleTruncation (x : W) (i : ℕ) :
    (decompose moduleGrade (x : M) i : M) ∈ W := by
  by_cases hi : d₀ ≤ i
  · exact mem_gradedModuleTruncation_of_degree_le ringGrade moduleGrade d₀ hi
      (decompose moduleGrade (x : M) i).2
  · rw [x.property i (Nat.lt_of_not_ge hi)]
    exact (W).zero_mem

/-- The truncation inherits its degree pieces as submonoids of the actual subtype. -/
@[expose]
def gradedModuleTruncationGrade (d : ℕ) : AddSubmonoid W :=
  gradedSubmoduleGrade moduleGrade W d

local notation "gradeW" => gradedModuleTruncationGrade ringGrade moduleGrade d₀

@[simp]
theorem mem_gradedModuleTruncationGrade {d : ℕ} {x : W} :
    x ∈ gradeW d ↔ (x : M) ∈ moduleGrade d :=
  Iff.rfl

instance gradedModuleTruncationGrade_gradedSMul : SetLike.GradedSMul ringGrade gradeW where
  smul_mem {i j r x} hr hx := by
    change r • (x : M) ∈ moduleGrade (i + j)
    exact SetLike.GradedSMul.smul_mem hr (show (x : M) ∈ moduleGrade j from hx)

@[no_expose]
instance gradedModuleTruncationGrade_decomposition : Decomposition gradeW :=
  gradedSubmoduleDecomposition moduleGrade W fun i x hx ↦
    component_mem_gradedModuleTruncation ringGrade moduleGrade d₀ ⟨x, hx⟩ i

instance gradedModuleTruncation_finite [IsNoetherian R M] : Module.Finite R W :=
  Module.Finite.of_fg (IsNoetherian.noetherian W)

end QtSelection.Algebra
