import QtSelection.Geometry.Polygraph.RankTwoMonomialSpan

/-!
# The positive horizontal degrees of Haiman's second-axis family

The polynomials of Haiman's equation (91) span all the positive horizontal degrees
among the normal monomials of Haiman's equation (97) in the actual specialization.
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph.RankTwo

universe u

variable (R : Type u) [CommRing R] {l : ℕ}

local notation "Q" => Specialization R (Fin l)
local notation "sₚ" => specialize R (Fin l)
local notation "x₂" => sₚ (x R (Fin l) 1)

/-- The span of the specialized boundary polynomials on the second axis. -/
def secondAxisSpan : Submodule R Q :=
  Submodule.span R (Set.range fun p : (Fin l → Fin 2) × ℕ ↦ sₚ (secondAxisPolynomial R p.1 p.2))

theorem specialize_secondAxisPolynomial_mem_span (f : Fin l → Fin 2) (h : ℕ) :
    sₚ (secondAxisPolynomial R f h) ∈ secondAxisSpan (l := l) R :=
  Submodule.subset_span ⟨(f, h), rfl⟩

/-- Formula (91) after the three coordinates in (96) have been set to zero. -/
theorem specialize_secondAxisPolynomial_pos (f : Fin l → Fin 2) {h : ℕ} (hh : 0 < h) :
    sₚ (secondAxisPolynomial R f h) =
      x₂ ^ (h - (smallestAssigned f h).card) *
        (∏ i ∈ smallestAssigned f h, (sₚ (a R i) - x₂)) *
        (∏ j ∈ remainingAssigned f h, sₚ (b R j)) := by
  rw [secondAxisPolynomial, ite_eq_right hh.ne']
  simp only [map_mul, map_pow, map_prod, map_sub, specialize_x_zero, specialize_y, sub_zero]

private def assignmentFromSet (S : Finset (Fin l)) (i : Fin l) : Fin 2 :=
  if i ∈ S then 0 else 1

@[simp] private theorem firstAssigned_assignmentFromSet (S : Finset (Fin l)) :
    firstAssigned (assignmentFromSet S) = S := by
  ext i
  rw [mem_firstAssigned, assignmentFromSet]
  by_cases hi : i ∈ S <;> simp [hi]

private theorem smallestAssigned_assignmentFromSet_of_card_le (S : Finset (Fin l)) {h : ℕ}
    (hS : S.card ≤ h) : smallestAssigned (assignmentFromSet S) h = S := by
  rw [smallestAssigned, firstAssigned_assignmentFromSet,
    List.take_of_length_le (by rwa [Finset.length_sort]), Finset.sort_toFinset]

private theorem smallestAssigned_assignmentFromSet_union (S T : Finset (Fin l))
    (hST : ∀ i ∈ S, ∀ j ∈ T, i < j) :
    smallestAssigned (assignmentFromSet (S ∪ T)) S.card = S := by
  have hsorted : (S.sort ++ T.sort).SortedLT := by
    apply List.sortedLT_append.mpr
    refine ⟨S.sortedLT_sort, T.sortedLT_sort, ?_⟩
    intro i hi j hj
    exact hST i ((Finset.mem_sort (· ≤ ·)).mp hi) j ((Finset.mem_sort (· ≤ ·)).mp hj)
  have he : (S ∪ T).sort = S.sort ++ T.sort := (S ∪ T).sortedLT_sort.eq_of_mem_iff hsorted (by
    intro i
    simp)
  rw [smallestAssigned, firstAssigned_assignmentFromSet, he,
    ← Finset.length_sort (s := S) (· ≤ ·), List.take_append_length, Finset.sort_toFinset]

theorem prod_sub_mul_eq_prod_mul_of_annihilates
    {A : Type*} [CommRing A] {α : Type*} [DecidableEq α] (S : Finset α) (a : α → A)
    (x p : A) (hx : x * p = 0) :
    (∏ i ∈ S, (a i - x)) * p = (∏ i ∈ S, a i) * p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_assoc, ih, sub_mul]
    have hz : x * ((∏ j ∈ S, a j) * p) = 0 := by
      calc
        _ = (∏ j ∈ S, a j) * (x * p) := by ac_rfl
        _ = _ := by rw [hx, mul_zero]
    rw [hz, sub_zero, mul_assoc]

private theorem specializationMonomial_mem_secondAxisSpan_emptyVertical (k : ℕ)
    (S : Finset (Fin l)) (hpos : 0 < k + S.card) :
    specializationMonomial R k S ∅ ∈ secondAxisSpan (l := l) R := by
  rw [specializationMonomial_eq, Finset.prod_empty, mul_one]
  have he : (∏ i ∈ S, sₚ (a R i)) = ∏ i ∈ S, ((sₚ (a R i) - x₂) + x₂) := by
    apply Finset.prod_congr rfl
    intro i _
    exact (sub_add_cancel _ _).symm
  rw [he, Finset.prod_add, Finset.mul_sum]
  apply Submodule.sum_mem
  intro U hU
  have hsub : U ⊆ S := Finset.mem_powerset.mp hU
  let h := k + S.card
  have hsmall : smallestAssigned (assignmentFromSet U) h = U :=
    smallestAssigned_assignmentFromSet_of_card_le U ((Finset.card_le_card hsub).trans (Nat.le_add_left _ _))
  have hrem : remainingAssigned (assignmentFromSet U) h = ∅ := by
    simp [remainingAssigned, hsmall]
  have hm := specialize_secondAxisPolynomial_mem_span R (assignmentFromSet U) h
  rw [specialize_secondAxisPolynomial_pos R _ hpos, hsmall, hrem, Finset.prod_empty, mul_one] at hm
  have hdegree : h - U.card = k + (S \ U).card := by
    dsimp only [h]
    rw [Finset.card_sdiff_of_subset hsub]
    have := Finset.card_le_card hsub
    omega
  rw [hdegree, pow_add] at hm
  rw [Finset.prod_const, mul_comm (∏ i ∈ U, (sₚ (a R i) - x₂)), ← mul_assoc]
  exact hm

/-- Every normal monomial of positive horizontal degree is in the span of the second-axis family. -/
theorem specializationMonomial_mem_secondAxisSpan_of_pos (k : ℕ) (S T : Finset (Fin l))
    (hST : ∀ i ∈ S, ∀ j ∈ T, i < j) (hk : T.Nonempty → k = 0) (hpos : 0 < k + S.card) :
    specializationMonomial R k S T ∈ secondAxisSpan (l := l) R := by
  by_cases ht : T.Nonempty
  · have hS : 0 < S.card := by
      rw [hk ht, zero_add] at hpos
      exact hpos
    let f := assignmentFromSet (S ∪ T)
    have hs : smallestAssigned f S.card = S := smallestAssigned_assignmentFromSet_union S T hST
    have hdis : Disjoint S T := Finset.disjoint_left.mpr fun i hiS hiT ↦ lt_irrefl i (hST i hiS i hiT)
    have hr : remainingAssigned f S.card = T := by
      rw [remainingAssigned, hs]
      change firstAssigned (assignmentFromSet (S ∪ T)) \ S = T
      rw [firstAssigned_assignmentFromSet, Finset.union_sdiff_cancel_left hdis]
    have hvan : x₂ * (∏ j ∈ T, sₚ (b R j)) = 0 := by
      obtain ⟨j, hj⟩ := ht
      have hz : x₂ * sₚ (b R j) = 0 := by
        simpa only [map_mul] using specialize_x_one_mul_b R (Fin l) j
      rw [← Finset.mul_prod_erase T (fun i ↦ sₚ (b R i)) hj, ← mul_assoc, hz, zero_mul]
    have hm := specialize_secondAxisPolynomial_mem_span R f S.card
    rw [specialize_secondAxisPolynomial_pos R _ hS, hs, hr, Nat.sub_self, pow_zero, one_mul,
      prod_sub_mul_eq_prod_mul_of_annihilates _ _ _ _ hvan] at hm
    rw [specializationMonomial_eq, hk ht, pow_zero, one_mul]
    exact hm
  · have hT : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
    subst T
    exact specializationMonomial_mem_secondAxisSpan_emptyVertical R k S hpos

/-- To complete the spanning of the second-axis family it suffices to treat the pure vertical monomials. -/
theorem secondAxisSpan_eq_top_of_pureVertical
    (hvertical : ∀ T : Finset (Fin l), specializationMonomial R 0 ∅ T ∈ secondAxisSpan (l := l) R) :
    secondAxisSpan (l := l) R = ⊤ := by
  apply top_unique
  rw [← normalMonomials_span_eq_top R]
  apply Submodule.span_le.mpr
  rintro _ ⟨k, S, T, hST, hk, rfl⟩
  by_cases hpos : 0 < k + S.card
  · exact specializationMonomial_mem_secondAxisSpan_of_pos R k S T hST hk hpos
  · have hk₀ : k = 0 := by omega
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst k S
    exact hvertical T

end QtSelection.Geometry.Polygraph.RankTwo
