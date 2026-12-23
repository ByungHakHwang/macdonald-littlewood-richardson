/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Adapted from TauCetiProject/TauCeti at commit
f6a70c1b68fb4b512b07b51ae3725c4785d8a768.
TauCeti/RingTheory/MvPolynomial/Symmetric/Alternant.lean
Uses the matching declarations vendored by PartitionDivision on Lean 4.35.0.
-/
module
public import PartitionDivision.TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant

public section
open MvPolynomial Matrix Finset Equiv
namespace TauCeti
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {R : Type*} [CommRing R]
/-- Multiplying an alternant by `p_r`, `r > 0`, only needs the exponent moves onto a free position:
a move onto an occupied position repeats an exponent, and its alternant vanishes. -/
theorem psum_mul_alternant_eq_sum_filter {r : ℕ} (hr : 0 < r) (α : σ → ℕ)
    [DecidablePred fun j => ∀ i, α i ≠ α j + r] :
    psum σ R r * alternant σ R α =
      ∑ j ∈ univ.filter fun j => ∀ i, α i ≠ α j + r,
        alternant σ R (Function.update α j (α j + r)) := by
  rw [psum_mul_alternant]
  refine (sum_filter_of_ne fun j _ hj => ?_).symm
  by_contra hcol
  simp only [not_forall, not_not] at hcol
  obtain ⟨i, hi⟩ := hcol
  have hij : i ≠ j := by
    rintro rfl
    omega
  refine hj (alternant_eq_zero_of_not_injective fun hinj => hij (hinj ?_))
  rw [Function.update_of_ne hij, Function.update_self, hi]


theorem sum_monomial_mul_alternant {ι : Type*} (s : Finset ι) (d : ι → σ →₀ ℕ) (c : ι → R)
    (hf : (∑ i ∈ s, monomial (d i) (c i)).IsSymmetric) (α : σ → ℕ) :
    (∑ i ∈ s, monomial (d i) (c i)) * alternant σ R α =
      ∑ i ∈ s, c i • alternant σ R fun j => α j + d i j := by
  -- Renaming the symmetric factor along `τ` attaches its exponents to the variables `X (τ j)`.
  have key : ∀ τ : Perm σ,
      (∑ i ∈ s, monomial (d i) (c i)) * ∏ j, (X (τ j) : MvPolynomial σ R) ^ α j =
        ∑ i ∈ s, c i • ∏ j, (X (τ j) : MvPolynomial σ R) ^ (α j + d i j) := by
    intro τ
    rw [← hf τ, map_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_mul, rename_C, map_prod,
      smul_eq_C_mul, mul_assoc, ← prod_mul_distrib]
    simp only [map_pow, rename_X, pow_add, mul_comm]
  simp only [alternant_eq_sum, mul_sum, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  rw [mul_smul_comm, key, smul_sum]
  exact sum_congr rfl fun i _ => smul_comm _ _ _

end TauCeti
