module

public import QtSelection.Macdonald.Dominance
public import PartitionDivision.Division.MacdonaldPieri

/-!
# Elementary products and dominance of monomial supports

Each factor of an elementary product chooses a subset of the variables.
Choosing the initial segment in every factor gives the exponent of the
conjugate shape. Every other choice is bounded by its prefix sums.
-/

@[expose] public section

open Finset
open scoped MonomialOrder Pointwise

namespace QtSelection.Macdonald

open MvPolynomial

variable {K : Type*} [CommSemiring K] [Nontrivial K] {N : ℕ}

/-- The sum of the first `k` components of an exponent vector. -/
def prefixExponentSum (k : ℕ) (a : Fin N →₀ ℕ) : ℕ :=
  ∑ i ∈ prefixRows N k, a i

private theorem prefixExponentSum_add (k : ℕ) (a b : Fin N →₀ ℕ) :
    prefixExponentSum k (a + b) = prefixExponentSum k a + prefixExponentSum k b := by
  simp only [prefixExponentSum, Finsupp.add_apply, Finset.sum_add_distrib]

private theorem prefixExponentSum_indicator (k : ℕ) (I : Finset (Fin N)) :
    prefixExponentSum k (∑ i ∈ I, Finsupp.single i 1) = ((prefixRows N k) ∩ I).card := by
  simp only [prefixExponentSum, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Finset.sum_ite_eq']
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rfl

/-- The exponent obtained by choosing the first `r` variables from each factor `e_r`. -/
noncomputable def elementaryExponent (N : ℕ) (parts : Multiset ℕ) : Fin N →₀ ℕ :=
  (parts.map (fun r ↦ partitionVectorFinsupp (Nat.PartitionVector.Pieri.prefixOnes r))).sum

private theorem elementaryExponent_cons (N r : ℕ) (rest : Multiset ℕ) :
    elementaryExponent N (r ::ₘ rest) =
      partitionVectorFinsupp (Nat.PartitionVector.Pieri.prefixOnes r) + elementaryExponent N rest := by
  simp only [elementaryExponent, Multiset.map_cons, Multiset.sum_cons]

theorem elementaryExponent_apply (N : ℕ) (parts : Multiset ℕ) (i : Fin N) :
    elementaryExponent N parts i = (parts.filter (fun r ↦ i.val < r)).card := by
  induction parts using Multiset.induction_on with
  | empty => simp [elementaryExponent]
  | cons r rest ih =>
    simp only [elementaryExponent, Multiset.map_cons, Multiset.sum_cons, Finsupp.add_apply,
      partitionVectorFinsupp_apply, Nat.PartitionVector.Pieri.prefixOnes_apply] at ih ⊢
    rw [ih]
    by_cases h : i.val < r <;> simp [h, Nat.add_comm]

private theorem prefixExponentSum_le_esymm {r : ℕ} (h : r ≤ N) (k : ℕ)
    {a : Fin N →₀ ℕ} (ha : a ∈ (esymm (Fin N) K r).support) :
    prefixExponentSum k a ≤ prefixExponentSum k
      (partitionVectorFinsupp (Nat.PartitionVector.Pieri.prefixOnes (N := N) r)) := by
  rw [support_esymm, Finset.mem_image] at ha
  obtain ⟨I, hI, rfl⟩ := ha
  rw [prefixExponentSum_indicator, Macdonald.partitionVectorFinsupp_prefixOnes]
  change _ ≤ prefixExponentSum k (∑ i ∈ prefixRows N r, Finsupp.single i 1)
  rw [prefixExponentSum_indicator]
  have hcard (s : ℕ) : (prefixRows N s).card = min N s := by
    rw [prefixRows, Fin.card_filter_val_lt]
  have hInter : prefixRows N k ∩ prefixRows N r = prefixRows N (min k r) := by
    ext i
    simp [prefixRows, lt_min_iff]
  rw [hInter, hcard]
  have hleft := Finset.card_le_card (s := prefixRows N k ∩ I) Finset.inter_subset_left
  have hright := Finset.card_le_card (s := prefixRows N k ∩ I) Finset.inter_subset_right
  rw [hcard] at hleft
  rw [(Finset.mem_powersetCard.mp hI).2] at hright
  omega

/-- Every monomial in an elementary product is bounded by the leading prefix sums. -/
theorem elementaryProduct_prefixExponentSum_le (parts : Multiset ℕ)
    (hparts : ∀ r ∈ parts, r ≤ N) (k : ℕ) {a : Fin N →₀ ℕ}
    (ha : a ∈ ((parts.map (esymm (Fin N) K)).prod).support) :
    prefixExponentSum k a ≤ prefixExponentSum k (elementaryExponent N parts) := by
  classical
  induction parts using Multiset.induction_on generalizing a with
  | empty =>
    have hz : a = 0 := by simpa using ha
    subst a
    simp [elementaryExponent]
  | cons r rest ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons] at ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha)
    rw [elementaryExponent_cons, prefixExponentSum_add, prefixExponentSum_add]
    exact Nat.add_le_add (prefixExponentSum_le_esymm (hparts r (by simp)) k hb)
      (ih (fun s hs ↦ hparts s (by simp [hs])) hc)

private theorem degree_esymm_le (r : ℕ) :
    MonomialOrder.lex.degree (esymm (Fin N) K r) ≼[MonomialOrder.lex]
      partitionVectorFinsupp (Nat.PartitionVector.Pieri.prefixOnes r) := by
  rw [MonomialOrder.degree_le_iff]
  intro a ha
  rw [support_esymm, Finset.mem_image] at ha
  obtain ⟨I, hI, rfl⟩ := ha
  have h := Macdonald.toLex_sum_single_le_prefixOnes (N := N) I
  rwa [(Finset.mem_powersetCard.mp hI).2] at h

omit [Nontrivial K] in
private theorem coeff_esymm_initial {r : ℕ} (hr : r ≤ N) :
    (esymm (Fin N) K r).coeff
      (partitionVectorFinsupp (Nat.PartitionVector.Pieri.prefixOnes r)) = 1 := by
  classical
  let I := Nat.PartitionVector.Macdonald.prefixRows N r
  have hI : I ∈ (Finset.univ : Finset (Fin N)).powersetCard r := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    change (Finset.univ.filter fun i : Fin N ↦ i.val < r).card = r
    rw [Fin.card_filter_val_lt, min_eq_right hr]
  rw [esymm_eq_sum_monomial, coeff_sum, Macdonald.partitionVectorFinsupp_prefixOnes,
    Finset.sum_eq_single_of_mem I hI]
  · simp [I]
  · intro J _ hne
    rw [coeff_monomial]
    split_ifs with h
    · exact (hne (Macdonald.sum_single_injective h)).elim
    · rfl

private theorem degree_elementaryProduct_le (parts : Multiset ℕ) :
    MonomialOrder.lex.degree ((parts.map (esymm (Fin N) K)).prod) ≼[MonomialOrder.lex]
      elementaryExponent N parts := by
  induction parts using Multiset.induction_on with
  | empty => simp [elementaryExponent]
  | cons r rest ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, elementaryExponent, Multiset.sum_cons] at ih ⊢
    apply MonomialOrder.degree_mul_le.trans
    rw [map_add, map_add]
    exact add_le_add (degree_esymm_le r) ih

/-- The coefficient of the leading exponent of an elementary product is one. -/
theorem coeff_elementaryProduct_leading (parts : Multiset ℕ) (hparts : ∀ r ∈ parts, r ≤ N) :
    ((parts.map (esymm (Fin N) K)).prod).coeff (elementaryExponent N parts) = 1 := by
  induction parts using Multiset.induction_on with
  | empty => simp [elementaryExponent]
  | cons r rest ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, elementaryExponent_cons]
    rw [MonomialOrder.coeff_mul_of_add_of_degree_le (degree_esymm_le r)
      (degree_elementaryProduct_le rest), coeff_esymm_initial (hparts r (by simp)), one_mul]
    exact ih (fun s hs ↦ hparts s (by simp [hs]))

end QtSelection.Macdonald
