import QtSelection.Geometry.Polygraph.RankTwoRelations


/-!
# The rank-two normal monomials in Haiman §4.6

The quadratic relations allow one to reduce the exponents of the additional
variables and order horizontal factors before vertical factors. This gives the
spanning statement for the monomials of Haiman's equation (97) over any coefficient ring.
-/

noncomputable section

universe u

namespace QtSelection.Geometry.Polygraph.RankTwo

section Sorting

variable {A : Type u} [CommMonoid A] {l : ℕ}

/-- Cross relations permit sorting all horizontal factors before all vertical factors. -/
theorem exists_sorted_product (a b : Fin l → A)
    (hcross : ∀ i j, a j * b i = a i * b j)
    (S T : Finset (Fin l)) (hDisjoint : Disjoint S T) :
    ∃ S' T' : Finset (Fin l), (∀ i ∈ S', ∀ j ∈ T', i < j) ∧
      (∏ i ∈ S', a i) * (∏ j ∈ T', b j) = (∏ i ∈ S, a i) * (∏ j ∈ T, b j) := by
  classical
  by_cases hSort : ∀ i ∈ S, ∀ j ∈ T, i < j
  · exact ⟨S, T, hSort, rfl⟩
  push Not at hSort
  obtain ⟨i, hi, j, hj, hji⟩ := hSort
  have hne : j ≠ i := fun e ↦ Finset.disjoint_left.mp hDisjoint hi (e ▸ hj)
  have hlt : j < i := by omega
  have hjS : j ∉ S := fun h ↦ Finset.disjoint_left.mp hDisjoint h hj
  have hiT : i ∉ T := fun h ↦ Finset.disjoint_left.mp hDisjoint hi h
  have hjErase : j ∉ S.erase i := fun h ↦ hjS (Finset.mem_of_mem_erase h)
  have hiErase : i ∉ T.erase j := fun h ↦ hiT (Finset.mem_of_mem_erase h)
  let U := insert j (S.erase i)
  let V := insert i (T.erase j)
  have hUV : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro x hU hV
    simp only [U, V, Finset.mem_insert, Finset.mem_erase] at hU hV
    rcases hU with rfl | ⟨hx₁, hx₂⟩ <;> rcases hV with rfl | ⟨hy₁, hy₂⟩
    · exact (lt_irrefl _ hlt)
    · exact hy₁ rfl
    · exact hx₁ rfl
    · exact Finset.disjoint_left.mp hDisjoint hx₂ hy₂
  have hEqual : (∏ i ∈ U, a i) * (∏ j ∈ V, b j) =
      (∏ i ∈ S, a i) * (∏ j ∈ T, b j) := by
    change (∏ x ∈ insert j (S.erase i), a x) * (∏ x ∈ insert i (T.erase j), b x) = _
    rw [Finset.prod_insert hjErase, Finset.prod_insert hiErase,
      ← Finset.mul_prod_erase S a hi, ← Finset.mul_prod_erase T b hj]
    calc
      _ = (a j * b i) * ((∏ x ∈ S.erase i, a x) * (∏ x ∈ T.erase j, b x)) := by ac_rfl
      _ = (a i * b j) * ((∏ x ∈ S.erase i, a x) * (∏ x ∈ T.erase j, b x)) := by rw [hcross i j]
      _ = _ := by ac_rfl
  have hDecrease : (∑ x ∈ U, x.val) < ∑ x ∈ S, x.val := by
    change (∑ x ∈ insert j (S.erase i), x.val) < _
    rw [Finset.sum_insert hjErase, ← Finset.add_sum_erase S (fun x ↦ x.val) hi]
    exact Nat.add_lt_add_right hlt _
  obtain ⟨S', T', hs, hprod⟩ := exists_sorted_product a b hcross U V hUV
  exact ⟨S', T', hs, hprod.trans hEqual⟩
termination_by ∑ x ∈ S, x.val
decreasing_by exact hDecrease

end Sorting

open MvPolynomial

variable (R : Type u) [CommRing R] {l : ℕ}

local notation "Q" => Specialization R (Fin l)
local notation "sₚ" => specialize R (Fin l)
local notation "x₂" => sₚ (x R (Fin l) 1)

private def additionalHorizontal (i : Fin l) : Q := sₚ (a R i)
private def additionalVertical (i : Fin l) : Q := sₚ (b R i)

local notation "a₀" => additionalHorizontal (l := l) R
local notation "b₀" => additionalVertical (l := l) R

/-- A monomial with squarefree supports in the two additional variable families. -/
def specializationMonomial (k : ℕ) (S T : Finset (Fin l)) : Q :=
  x₂ ^ k * (∏ i ∈ S, a₀ i) * (∏ j ∈ T, b₀ j)

theorem specializationMonomial_eq (k : ℕ) (S T : Finset (Fin l)) :
    specializationMonomial R k S T =
      x₂ ^ k * (∏ i ∈ S, sₚ (a R i)) * (∏ j ∈ T, sₚ (b R j)) := rfl

/-- The normal monomials of Haiman's equation (97). -/
def normalMonomials : Set Q :=
  {p | ∃ k S T, (∀ i ∈ S, ∀ j ∈ T, i < j) ∧ (T.Nonempty → k = 0) ∧
    specializationMonomial R k S T = p}

private def squarefreeMonomials : Set Q :=
  Set.range fun t : ℕ × Finset (Fin l) × Finset (Fin l) ↦ specializationMonomial R t.1 t.2.1 t.2.2

private abbrev monomialSpan := Submodule.span R (squarefreeMonomials (l := l) R)

private theorem specializationMonomial_mem_span (k : ℕ) (S T : Finset (Fin l)) :
    specializationMonomial R k S T ∈ monomialSpan (l := l) R :=
  Submodule.subset_span ⟨(k, S, T), rfl⟩

private theorem additionalHorizontal_square (i : Fin l) : a₀ i * a₀ i = a₀ i * x₂ := by
  have h := specialize_a_sq R (Fin l) i
  rwa [map_sub, map_pow, map_mul, pow_two, sub_eq_zero] at h

private theorem additionalVertical_square (i : Fin l) : b₀ i * b₀ i = 0 := by
  have h := specialize_b_sq R (Fin l) i
  rwa [map_pow, pow_two] at h

private theorem monomial_mul_originalHorizontal (k : ℕ) (S T : Finset (Fin l)) :
    specializationMonomial R k S T * x₂ ∈ monomialSpan (l := l) R := by
  have he : specializationMonomial R k S T * x₂ = specializationMonomial R (k + 1) S T := by
    unfold specializationMonomial
    rw [pow_succ]
    ac_rfl
  rw [he]
  exact specializationMonomial_mem_span R _ _ _

private theorem monomial_mul_additionalHorizontal (k : ℕ) (S T : Finset (Fin l)) (i : Fin l) :
    specializationMonomial R k S T * a₀ i ∈ monomialSpan (l := l) R := by
  by_cases hi : i ∈ S
  · have he : specializationMonomial R k S T * a₀ i = specializationMonomial R (k + 1) S T := by
      unfold specializationMonomial
      rw [pow_succ, ← Finset.mul_prod_erase S a₀ hi]
      calc
        _ = (x₂ ^ k * (∏ j ∈ S.erase i, a₀ j) * (∏ j ∈ T, b₀ j)) * (a₀ i * a₀ i) := by ac_rfl
        _ = _ := by rw [additionalHorizontal_square R i]; ac_rfl
    rw [he]
    exact specializationMonomial_mem_span R _ _ _
  · have he : specializationMonomial R k S T * a₀ i = specializationMonomial R k (insert i S) T := by
      unfold specializationMonomial
      rw [Finset.prod_insert hi]
      ac_rfl
    rw [he]
    exact specializationMonomial_mem_span R _ _ _

private theorem monomial_mul_additionalVertical (k : ℕ) (S T : Finset (Fin l)) (i : Fin l) :
    specializationMonomial R k S T * b₀ i ∈ monomialSpan (l := l) R := by
  by_cases hi : i ∈ T
  · have he : specializationMonomial R k S T * b₀ i = 0 := by
      unfold specializationMonomial
      rw [← Finset.mul_prod_erase T b₀ hi]
      calc
        _ = (x₂ ^ k * (∏ j ∈ S, a₀ j) * (∏ j ∈ T.erase i, b₀ j)) * (b₀ i * b₀ i) := by ac_rfl
        _ = _ := by rw [additionalVertical_square R i, mul_zero]
    rw [he]
    exact Submodule.zero_mem _
  · have he : specializationMonomial R k S T * b₀ i = specializationMonomial R k S (insert i T) := by
      unfold specializationMonomial
      rw [Finset.prod_insert hi]
      ac_rfl
    rw [he]
    exact specializationMonomial_mem_span R _ _ _

private theorem mul_mem_span_of_generators (z : Q)
    (hz : ∀ u ∈ squarefreeMonomials R, u * z ∈ monomialSpan R) {p : Q}
    (hp : p ∈ monomialSpan R) : p * z ∈ monomialSpan R :=
  (Submodule.span_le (p := (monomialSpan R).comap (LinearMap.mulRight R z))).mpr hz hp

private theorem monomial_mul_variable (k : ℕ) (S T : Finset (Fin l))
    (v : (Fin 2 × Bool) ⊕ (Fin l × Bool)) :
    specializationMonomial R k S T * sₚ (X v) ∈ monomialSpan (l := l) R := by
  rcases v with ⟨s, c⟩ | ⟨i, c⟩
  · cases c
    · fin_cases s
      · change specializationMonomial R k S T * sₚ (x R (Fin l) 0) ∈ _
        rw [specialize_x_zero, mul_zero]
        exact Submodule.zero_mem _
      · exact monomial_mul_originalHorizontal R k S T
    · change specializationMonomial R k S T * sₚ (y R (Fin l) s) ∈ _
      rw [specialize_y, mul_zero]
      exact Submodule.zero_mem _
  · cases c
    · exact monomial_mul_additionalHorizontal R k S T i
    · exact monomial_mul_additionalVertical R k S T i

private theorem mem_monomialSpan (z : Q) : z ∈ monomialSpan (l := l) R := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  change sₚ p ∈ monomialSpan (l := l) R
  induction p using MvPolynomial.induction_on with
  | C r =>
    have hOne : (1 : Q) ∈ monomialSpan (l := l) R := by
      simpa [specializationMonomial] using
        specializationMonomial_mem_span (l := l) R 0 ∅ ∅
    change algebraMap R Q r ∈ _
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r hOne
  | add p q hp hq =>
    rw [map_add]
    exact Submodule.add_mem _ hp hq
  | mul_X p v hp =>
    rw [map_mul]
    apply mul_mem_span_of_generators R _ (hp := hp)
    rintro _ ⟨⟨k, S, T⟩, rfl⟩
    exact monomial_mul_variable R k S T v

private theorem specializationMonomial_mem_normalSpan (k : ℕ) (S T : Finset (Fin l)) :
    specializationMonomial R k S T ∈ Submodule.span R (normalMonomials (l := l) R) := by
  by_cases h : Disjoint S T
  · cases k with
    | zero =>
      have hcross (i j : Fin l) : a₀ j * b₀ i = a₀ i * b₀ j := by
        have hz := specialize_cross R (Fin l) i j
        rwa [map_sub, map_mul, map_mul, sub_eq_zero] at hz
      obtain ⟨S', T', hs, he⟩ := exists_sorted_product a₀ b₀ hcross S T h
      apply Submodule.subset_span
      refine ⟨0, S', T', hs, fun _ ↦ rfl, ?_⟩
      simpa only [specializationMonomial, pow_zero, one_mul] using he
    | succ k =>
      by_cases ht : T.Nonempty
      · obtain ⟨j, hj⟩ := ht
        have hz : x₂ * b₀ j = 0 := by
          simpa only [additionalVertical, map_mul] using specialize_x_one_mul_b R (Fin l) j
        have he : specializationMonomial R (k + 1) S T = 0 := by
          unfold specializationMonomial
          rw [pow_succ, ← Finset.mul_prod_erase T b₀ hj]
          calc
            _ = (x₂ ^ k * (∏ i ∈ S, a₀ i) * (∏ i ∈ T.erase j, b₀ i)) * (x₂ * b₀ j) := by ac_rfl
            _ = _ := by rw [hz, mul_zero]
        rw [he]
        exact Submodule.zero_mem _
      · have hT : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
        subst T
        exact Submodule.subset_span ⟨k + 1, S, ∅, by simp, by simp, rfl⟩
  · obtain ⟨i, hiS, hiT⟩ := Finset.not_disjoint_iff.mp h
    have hz : a₀ i * b₀ i = 0 := by
      simpa only [additionalHorizontal, additionalVertical, map_mul] using specialize_a_mul_b R (Fin l) i
    have he : specializationMonomial R k S T = 0 := by
      unfold specializationMonomial
      rw [← Finset.mul_prod_erase S a₀ hiS, ← Finset.mul_prod_erase T b₀ hiT]
      calc
        _ = (x₂ ^ k * (∏ j ∈ S.erase i, a₀ j) * (∏ j ∈ T.erase i, b₀ j)) * (a₀ i * b₀ i) := by ac_rfl
        _ = _ := by rw [hz, mul_zero]
    rw [he]
    exact Submodule.zero_mem _

/-- The monomials of Haiman's equation (97) span the specialization of the rank-two polygraph. -/
theorem normalMonomials_span_eq_top :
    Submodule.span R (normalMonomials (l := l) R) = ⊤ := by
  apply top_unique
  intro z _
  have h : monomialSpan (l := l) R ≤ Submodule.span R (normalMonomials (l := l) R) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨k, S, T⟩, rfl⟩
    exact specializationMonomial_mem_normalSpan R k S T
  exact h (mem_monomialSpan R z)

end QtSelection.Geometry.Polygraph.RankTwo
