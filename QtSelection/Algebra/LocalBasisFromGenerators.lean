module

public import Mathlib.RingTheory.LocalRing.Module

/-!
# A basis selected from local module generators
-/

public section

namespace QtSelection.Algebra

variable {R M ι : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

/-- A spanning family of a finite flat module over a local ring contains a finite subset of
indices whose corresponding vectors form a basis. -/
theorem exists_finset_basis_of_span_of_flat [Module.Finite R M] [Module.Flat R M]
    (v : ι → M) (hv : Submodule.span R (Set.range v) = ⊤) :
    ∃ (s : Finset ι) (b : Module.Basis (↥s) R M), ∀ i, b i = v i := by
  classical
  let : Module.Free R M := Module.free_of_flat_of_isLocalRing
  let : Module.FinitePresentation R M := Module.finitePresentation_of_projective R M
  obtain ⟨κ, a, b, hb⟩ := Module.exists_basis_of_span_of_flat v hv
  have ha : Function.Injective a := fun i j h ↦ b.injective (by rw [hb, hb, h])
  let : Finite κ := Module.Finite.finite_basis b
  let h : (Set.range a).Finite := Set.finite_range a
  let s := h.toFinset
  let e : κ ≃ ↥s := (Equiv.ofInjective a ha).trans <|
    Equiv.subtypeEquivRight fun j ↦ (Set.Finite.mem_toFinset h).symm
  refine ⟨s, b.reindex e, ?_⟩
  intro j
  rw [Module.Basis.reindex_apply, hb]
  exact congrArg (fun k : ↥s ↦ v k) (e.apply_symm_apply j)

end QtSelection.Algebra
