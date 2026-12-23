import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.RepresentationTheory.Subrepresentation

/-!
# Exhausting a finite-dimensional representation by simple pieces

Pairwise nonisomorphic simple submodules lie in independent isotypic
components. If their dimensions add up to the ambient dimension, their
internal direct sum is the whole representation.
-/

noncomputable section

open scoped DirectSum MonoidAlgebra

namespace QtSelection.LR.Horn

variable {A V ι : Type*} [Ring A] [AddCommGroup V] [Module A V]

section Dimension

variable {K : Type*} [Field K] [Algebra K A] [Module K V] [IsScalarTower K A V]
  [FiniteDimensional K V] [Fintype ι]

omit [FiniteDimensional K V] [Fintype ι] in
private theorem iSupIndep_restrictScalars (S : ι → Submodule A V) (h : iSupIndep S) :
    iSupIndep (fun i ↦ (S i).restrictScalars K) := by
  intro i
  apply disjoint_iff.mpr
  have hi := congrArg (Submodule.restrictScalars K) (disjoint_iff.mp (h i))
  simpa only [Submodule.restrictScalars_inf, Submodule.restrictScalars_iSup, Submodule.restrictScalars_bot] using hi

/-- An independent family's dimension sum certifies that it exhausts
the ambient module, even when the submodules are over a larger algebra. -/
theorem iSup_eq_top_of_iSupIndep_of_sum_finrank_eq (S : ι → Submodule A V) (h : iSupIndep S)
    (hDim : (∑ i, Module.finrank K ((S i).restrictScalars K)) = Module.finrank K V) :
    (⨆ i, S i) = ⊤ := by
  classical
  let T (i : ι) := (S i).restrictScalars K
  let f : (Π₀ i, T i) →ₗ[K] V := DFinsupp.lsum ℕ fun i ↦ (T i).subtype
  have hT : iSupIndep T := iSupIndep_restrictScalars S h
  have hRank : Module.finrank K (⨆ i, T i : Submodule K V) = Module.finrank K V := by
    calc
      _ = Module.finrank K (LinearMap.range f) := by rw [Submodule.iSup_eq_range_dfinsupp_lsum]
      _ = Module.finrank K (Π₀ i, T i) := (LinearEquiv.ofInjective f hT.dfinsupp_lsum_injective).finrank_eq.symm
      _ = ∑ i, Module.finrank K (T i) := Module.finrank_directSum K _
      _ = _ := hDim
  have hTop : (⨆ i, T i) = ⊤ := Submodule.eq_top_of_finrank_eq hRank
  simpa only [T, ← Submodule.restrictScalars_iSup, Submodule.restrictScalars_eq_top_iff] using hTop

end Dimension

end QtSelection.LR.Horn
