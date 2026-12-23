import QtSelection.LR.Horn.Spectra.SimpleModuleIsotypicTensor
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Isotypic ranges of independent simple copies

An injective map from a direct sum of copies of one simple module
gives a semisimple isotypic range. Its vector-space dimension is the
number of copies times the dimension of one copy.
-/

noncomputable section

open scoped DirectSum TensorProduct
open Module

namespace QtSelection.LR.Horn

variable {K A V W ι : Type*} [Field K] [Ring A] [Algebra K A]
  [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower K A V]
  [AddCommGroup W] [Module A W]

include K in
/-- A range of independent copies of a simple module is semisimple
and all its simple submodules have the original type. -/
theorem semisimple_isotypic_range_of_injective_simple_copies [IsSimpleModule A V]
    (f : (Π₀ _ : ι, V) →ₗ[A] W) (hf : Function.Injective f) :
    IsSemisimpleModule A (LinearMap.range f) ∧ IsIsotypicOfType A (LinearMap.range f) V := by
  classical
  obtain ⟨hSemisimple,hIso⟩ :=
    semisimple_isotypic_tensorProduct_trivialRight (A := A) (V := V) (K := K) (W := ι →₀ K)
  let e : V ⊗[K] (ι →₀ K) ≃ₗ[A] LinearMap.range f :=
    (TensorProduct.finsuppScalarRight K A V ι).trans
      ((finsuppLequivDFinsupp A).trans (LinearEquiv.ofInjective f hf))
  exact ⟨IsSemisimpleModule.congr e.symm, e.isIsotypicOfType_iff.mp hIso⟩

variable [Module K W] [IsScalarTower K A W] [Fintype ι] [Module.Finite K V]

/-- The dimension of an injective range of copies is the number of
copies times the dimension of their common source. -/
theorem finrank_range_of_injective_simple_copies (f : (Π₀ _ : ι, V) →ₗ[A] W)
    (hf : Function.Injective f) :
    Module.finrank K ((LinearMap.range f).restrictScalars K) = Fintype.card ι * Module.finrank K V := by
  let e := (LinearEquiv.ofInjective f hf).restrictScalars K
  change Module.finrank K (LinearMap.range f) = _
  rw [← e.finrank_eq]
  change Module.finrank K (⨁ _ : ι, V) = _
  rw [Module.finrank_directSum]
  simp

end QtSelection.LR.Horn
