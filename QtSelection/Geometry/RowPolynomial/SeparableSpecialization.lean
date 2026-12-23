import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Separability detected by a specialization

A separable specialization detects a nonzero resultant in the original
coefficient ring. A further injective coefficient map preserves that
nonvanishing and hence separability.
-/

namespace Polynomial

private theorem separable_map_iff_map_resultant_ne_zero
    {R L : Type*} [CommRing R] [Field L] [CharZero L]
    {p : Polynomial R} (hp : p.Monic) (f : R →+* L) :
    (p.map f).Separable ↔ f (p.resultant p.derivative p.natDegree (p.natDegree - 1)) ≠ 0 := by
  have heq : (p.map f).resultant (p.map f).derivative =
      f (p.resultant p.derivative p.natDegree (p.natDegree - 1)) := by
    rw [natDegree_derivative, hp.natDegree_map, derivative_map, resultant_map_map]
  rw [separable_def, ← isUnit_resultant_iff_isCoprime (hp.map f), heq, isUnit_iff_ne_zero]

/-- If a monic polynomial has a separable characteristic-zero specialization,
it remains separable after every injective characteristic-zero coefficient map. -/
theorem separable_map_of_monic_of_separable_specialization
    {R F K : Type*} [CommRing R] [Nontrivial R] [Field F] [CharZero F] [Field K] [CharZero K]
    {p : Polynomial R} (hp : p.Monic) (φ : R →+* F) (ψ : R →+* K)
    (hψ : Function.Injective ψ) (hφ : (p.map φ).Separable) :
    (p.map ψ).Separable := by
  apply (separable_map_iff_map_resultant_ne_zero hp ψ).mpr
  intro hzero
  have hr := hψ (hzero.trans (map_zero ψ).symm)
  exact (separable_map_iff_map_resultant_ne_zero hp φ).mp hφ (by rw [hr, map_zero])

end Polynomial
