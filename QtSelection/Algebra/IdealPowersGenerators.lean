module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Generators of powers of a polynomial ideal
-/

@[expose] public section

namespace QtSelection.Algebra

variable {R : Type*} [CommRing R]

/-- The finite products of generators span each ideal power. -/
theorem span_pow_eq_span_fin_prod (S : Set R) (d : ℕ) :
    Ideal.span S ^ d =
      Ideal.span {r | ∃ f : Fin d → R, (∀ i, f i ∈ S) ∧ (∏ i, f i) = r} := by
  induction d with
  | zero =>
    have he : {r | ∃ f : Fin 0 → R, (∀ i, f i ∈ S) ∧ (∏ i, f i) = r} = {(1 : R)} := by
      ext r
      simp only [Set.mem_ofPred_eq, Finset.univ_eq_empty, Finset.prod_empty, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, he⟩ ↦ he.symm, fun h ↦ ⟨Fin.elim0, fun i ↦ Fin.elim0 i, h.symm⟩⟩
    rw [pow_zero, he, Ideal.span_singleton_one, Ideal.one_eq_top]
  | succ d ih =>
    rw [pow_succ', ih, Ideal.span_mul_span]
    congr 1
    ext r
    constructor
    · rintro ⟨x, hx, y, ⟨f, hf, rfl⟩, rfl⟩
      refine ⟨Fin.cons x f, ?_, ?_⟩
      · intro i
        exact Fin.cases (by simpa only [Fin.cons_zero] using hx)
          (fun j ↦ by simpa only [Fin.cons_succ] using hf j) i
      · rw [Fin.prod_univ_succ, Fin.cons_zero]
        rfl
    · rintro ⟨f, hf, rfl⟩
      refine ⟨f 0, hf 0, ∏ i : Fin d, f i.succ, ⟨fun i ↦ f i.succ, fun i ↦ hf i.succ, rfl⟩, ?_⟩
      rw [Fin.prod_univ_succ]

end QtSelection.Algebra
