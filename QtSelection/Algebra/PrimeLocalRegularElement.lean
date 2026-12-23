module

public import QtSelection.Algebra.CohenMacaulayAssociated

import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Regular elements detected by prime-local depths
-/

public section

namespace QtSelection.Algebra

universe u

variable {R M : Type u} [CommRing R] [IsNoetherianRing R]
variable [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- If the localization of a finite module has positive depth at every
prime containing `I`, the ideal `I` contains a regular element for the module. -/
theorem exists_isSMulRegular_mem_of_primeLocalDepth_pos (I : Ideal R)
    (hPos : ∀ (p : Ideal R) [p.IsPrime], I ≤ p →
      0 < IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p) (LocalizedModule.AtPrime p M))) :
    ∃ r ∈ I, IsSMulRegular M r := by
  by_contra h
  have hCover : (I : Set R) ⊆ ⋃ p ∈ associatedPrimes R M, (p : Set R) := by
    rw [biUnion_associatedPrimes_eq_compl_regular]
    intro r hr hreg
    exact h ⟨r, hr, hreg⟩
  obtain ⟨p, hp, hIp⟩ :=
    (I.subset_union_prime_finite (associatedPrimes.finite R M) (f := id)
      0 0 (fun _ hp _ _ ↦ hp.isPrime)).mp hCover
  let hPrime : p.IsPrime := hp.isPrime
  exact (ne_of_gt (hPos p hIp)) (localizedModuleDepth_eq_zero_at_associated hp)

end QtSelection.Algebra
