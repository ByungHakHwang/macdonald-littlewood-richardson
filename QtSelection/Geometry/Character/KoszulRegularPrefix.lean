import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Prefixes of weakly regular Koszul generators

Splitting off the last generator identifies weak regularity with weak
regularity of the prefix and injective multiplication on the prefix quotient.
-/

namespace QtSelection.Geometry.Koszul

open RingTheory.Sequence
open scoped Pointwise

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Weak regularity for a family indexed by `Fin (n + 1)` splits at the last index. -/
theorem isWeaklyRegular_ofFn_succ_iff (a : Fin (n + 1) → R) :
    IsWeaklyRegular R (List.ofFn a) ↔
      IsWeaklyRegular R (List.ofFn (a ∘ Fin.castSucc)) ∧
        IsSMulRegular (R ⧸ Ideal.span (Set.range (a ∘ Fin.castSucc))) (a (Fin.last n)) := by
  have hspan : Ideal.ofList (List.ofFn (a ∘ Fin.castSucc)) • (⊤ : Submodule R R) =
      Ideal.span (Set.range (a ∘ Fin.castSucc)) := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact congrArg Ideal.span (Set.ext fun x ↦ List.mem_ofFn' _ x)
  rw [List.ofFn_succ_last, isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff]
  refine and_congr_right fun _ ↦ ?_
  change IsSMulRegular (R ⧸ (Ideal.ofList (List.ofFn (a ∘ Fin.castSucc)) •
    (⊤ : Submodule R R))) (a (Fin.last n)) ↔ _
  rw [hspan]

end QtSelection.Geometry.Koszul
