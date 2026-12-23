import QtSelection.Geometry.Column.Coinvariant
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Vanishing of the high-degree coinvariant components

Each coordinate in the coinvariant algebra satisfies `xᵢ ^ n = 0`.
Every monomial of total degree greater than `n * (n - 1)` therefore vanishes.
-/

noncomputable section

namespace QtSelection.Geometry.Column

variable (K : Type*) [CommRing K] (n : ℕ)

/-- Every coordinate is annihilated by its `n`-th power in the coinvariant algebra. -/
theorem coordinate_pow_eq_zero (i : Fin n) : coordinate K n i ^ n = 0 := by
  have h := congrArg (Polynomial.eval (coordinate K n i)) (prod_linear_coordinate K n)
  rw [Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_X] at h
  rw [← h]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp

/-- A monomial whose total degree exceeds the uniform exponent bound has zero image. -/
theorem coinvariant_mk_monomial_eq_zero_of_degree_gt
    (a : Fin n →₀ ℕ) (c : K) (ha : n * (n - 1) < a.degree) :
    Ideal.Quotient.mk (coinvariantIdeal K n) (MvPolynomial.monomial a c) = 0 := by
  classical
  have hexp : ∃ i, n ≤ a i := by
    by_contra! h
    apply (not_le_of_gt ha)
    rw [Finsupp.degree_eq_sum]
    calc
      ∑ i, a i ≤ ∑ _i : Fin n, (n - 1) :=
        Finset.sum_le_sum (fun i _ ↦ Nat.le_pred_of_lt (h i))
      _ = n * (n - 1) := by simp
  obtain ⟨i, hi⟩ := hexp
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_mul, map_prod]
  apply mul_eq_zero_of_right
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [map_pow]
  exact pow_eq_zero_of_le hi (coordinate_pow_eq_zero K n i)

/-- Any homogeneous polynomial above the coordinate exponent bound maps to zero. -/
theorem coinvariant_mk_eq_zero_of_mem_homogeneous_of_degree_gt
    {d : ℕ} (hd : n * (n - 1) < d) {p : MvPolynomial (Fin n) K}
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin n) K d) :
    Ideal.Quotient.mk (coinvariantIdeal K n) p = 0 := by
  have hp' : p.IsHomogeneous d := hp
  nth_rw 1 [← MvPolynomial.support_sum_monomial_coeff p]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro a ha
  apply coinvariant_mk_monomial_eq_zero_of_degree_gt K n
  rwa [Finsupp.degree_apply, ← hp'.degree_eq_sum_deg_support ha]

/-- The homogeneous image in the coinvariant quotient vanishes above the bound. -/
theorem coinvariant_homogeneousImage_eq_bot_of_degree_gt {d : ℕ} (hd : n * (n - 1) < d) :
    (MvPolynomial.homogeneousSubmodule (Fin n) K d).map
      (Ideal.Quotient.mkₐ K (coinvariantIdeal K n)).toLinearMap = ⊥ := by
  apply bot_unique
  rintro _ ⟨p, hp, rfl⟩
  exact coinvariant_mk_eq_zero_of_mem_homogeneous_of_degree_gt K n hd hp

end QtSelection.Geometry.Column
