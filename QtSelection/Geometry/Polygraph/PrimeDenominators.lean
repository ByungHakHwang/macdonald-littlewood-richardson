import Mathlib.RingTheory.Localization.NumDen

/-!
# Detecting polynomial coefficients at principal prime divisors
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

open IsFractionRing IsLocalization

variable (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]

/-- Any scalar that clears a fraction is divisible by its reduced denominator. -/
theorem reducedDenominator_dvd_of_clears (x : F) {s : R}
    (hs : IsInteger R (algebraMap R F s * x)) : (den R x : R) ∣ s := by
  obtain ⟨v, hv⟩ := hs
  have he : (den R x : R) * v = s * num R x := by
    apply IsFractionRing.injective R F
    simp only [map_mul, hv]
    rw [← mul_assoc, mul_comm (algebraMap R F (den R x)) (algebraMap R F s), mul_assoc,
      mul_comm (algebraMap R F (den R x)) x,
      num_mul_den_eq_num_iff_eq'.mpr (rfl : x = x)]
  exact (num_den_reduced R x).symm.dvd_of_dvd_mul_right ⟨v, he.symm⟩

/-- A fraction with a denominator avoiding each prime element lies in the original domain. -/
theorem isInteger_of_clears_away_from_primes (x : F)
    (h : ∀ p : R, Prime p → ∃ s : R, ¬p ∣ s ∧ IsInteger R (algebraMap R F s * x)) :
    IsInteger R x := by
  apply (isUnit_den_iff (A := R) x).mp
  by_contra hu
  have hn : (den R x : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (den R x).property
  obtain ⟨p, hp, hd⟩ := WfDvdMonoid.exists_irreducible_factor hu hn
  obtain ⟨s, hs, hclears⟩ := h p (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp)
  exact hs (hd.trans (reducedDenominator_dvd_of_clears R x hclears))

end QtSelection.Geometry.Polygraph
