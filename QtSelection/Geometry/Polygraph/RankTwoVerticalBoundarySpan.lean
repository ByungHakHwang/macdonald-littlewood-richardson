import QtSelection.Geometry.Polygraph.RankTwoSecondAxisSpan

/-!
# Spanning in horizontal degree zero for Haiman's second-axis family
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph.RankTwo

universe u

variable (R : Type u) [CommRing R] {l : ℕ}

local notation "s₀" => specialize R (Fin l)
local notation "v" => fun i : Fin l ↦ s₀ (b R i)
local notation "V" => secondAxisSpan (l := l) R

private theorem constantPolynomial_mem_span (f : Fin l → Fin 2) : s₀ (constantPolynomial R f) ∈ V := by
  simpa [secondAxisPolynomial] using specialize_secondAxisPolynomial_mem_span R f 0

private theorem pureVertical_mem_span_of_contains_anchor (hl : 0 < l) (T : Finset (Fin l))
    (hi : (⟨0, hl⟩ : Fin l) ∈ T) : (∏ j ∈ T, v j) ∈ V := by
  let i₀ : Fin l := ⟨0, hl⟩
  let f : Fin l → Fin 2 := fun j ↦ if j ∈ T.erase i₀ then 1 else 0
  have hf : f i₀ = 0 := by simp [f]
  have hD : differentAssigned f i₀ = T.erase i₀ := by
    ext j
    by_cases hj : j ∈ T.erase i₀
    · have hfj : f j = 1 := ite_eq_left hj
      exact ⟨fun _ ↦ hj, fun _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_erase.mp hj).1, by rw [hfj, hf]; decide⟩⟩
    · have hfj : f j = 0 := ite_eq_right hj
      exact ⟨fun h ↦ (((Finset.mem_filter.mp h).2.2) (hfj.trans hf.symm)).elim,
        fun h ↦ (hj h).elim⟩
  have hm := constantPolynomial_mem_span R f
  rw [constantPolynomial, dite_eq_left hl] at hm
  change s₀ ((∏ j ∈ differentAssigned f i₀, (b R j - b R i₀)) *
    if f i₀ = 0 then b R i₀ - y R (Fin l) 1 else 1) ∈ V at hm
  rw [hD, ite_eq_left hf] at hm
  simp only [map_mul, map_prod, map_sub, specialize_y, sub_zero] at hm
  have hNil : v i₀ * v i₀ = 0 := by
    simpa only [map_pow, map_mul, pow_two] using specialize_b_sq R (Fin l) i₀
  have hp := prod_sub_mul_eq_prod_mul_of_annihilates (T.erase i₀) v (v i₀) (v i₀) hNil
  rw [hp] at hm
  rw [← Finset.mul_prod_erase T v hi, mul_comm]
  exact hm

private theorem product_difference_mem_span (hl : 0 < l) (T : Finset (Fin l))
    (hi : (⟨0, hl⟩ : Fin l) ∉ T) : (∏ j ∈ T, (v j - v ⟨0, hl⟩)) ∈ V := by
  let i₀ : Fin l := ⟨0, hl⟩
  let f : Fin l → Fin 2 := fun j ↦ if j ∈ T then 0 else 1
  have hf : f i₀ = 1 := by simp [f, i₀, hi]
  have hD : differentAssigned f i₀ = T := by
    ext j
    by_cases hj : j ∈ T
    · have hji : j ≠ i₀ := by
        intro e
        subst j
        exact hi hj
      simp [differentAssigned, f, i₀, hi, hj, hji]
    · simp [differentAssigned, f, i₀, hi, hj]
  have hm := constantPolynomial_mem_span R f
  rw [constantPolynomial, dite_eq_left hl] at hm
  change s₀ ((∏ j ∈ differentAssigned f i₀, (b R j - b R i₀)) *
    if f i₀ = 0 then b R i₀ - y R (Fin l) 1 else 1) ∈ V at hm
  rw [hD, hf] at hm
  simpa [show (1 : Fin 2) ≠ 0 by decide] using hm

/-- The pure vertical normal monomials belong to the second-axis span by Haiman's equation (90). -/
theorem specializationMonomial_mem_secondAxisSpan_pureVertical (T : Finset (Fin l)) :
    specializationMonomial R 0 ∅ T ∈ V := by
  rw [specializationMonomial_eq, pow_zero, Finset.prod_empty, one_mul, one_mul]
  by_cases hl : 0 < l
  · let i₀ : Fin l := ⟨0, hl⟩
    by_cases hi : i₀ ∈ T
    · exact pureVertical_mem_span_of_contains_anchor R hl T hi
    · have hEq : (∏ j ∈ T, v j) = ∏ j ∈ T, ((v j - v i₀) + v i₀) := by
        apply Finset.prod_congr rfl
        intro j _
        exact (sub_add_cancel _ _).symm
      rw [hEq, Finset.prod_add]
      apply Submodule.sum_mem
      intro S hS
      have hsub : S ⊆ T := Finset.mem_powerset.mp hS
      have hiS : i₀ ∉ S := fun h ↦ hi (hsub h)
      have hNil : (v i₀) ^ 2 = 0 := by
        simpa only [map_pow] using specialize_b_sq R (Fin l) i₀
      rw [Finset.prod_const]
      cases h : (T \ S).card with
      | zero => simpa only [pow_zero, mul_one] using product_difference_mem_span R hl S hiS
      | succ d =>
        cases d with
        | zero =>
          have hProd : v i₀ * v i₀ = 0 := (pow_two (v i₀)) ▸ hNil
          rw [pow_one, prod_sub_mul_eq_prod_mul_of_annihilates S v (v i₀) (v i₀) hProd, mul_comm _ (v i₀)]
          have hm := pureVertical_mem_span_of_contains_anchor R hl (insert i₀ S) (Finset.mem_insert_self _ _)
          rw [Finset.prod_insert hiS] at hm
          exact hm
        | succ d =>
          rw [show d + 1 + 1 = 2 + d by omega, pow_add, hNil, zero_mul, mul_zero]
          exact Submodule.zero_mem _
  · have hl₀ : l = 0 := by omega
    subst l
    have hT : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i ↦ Fin.elim0 i
    subst T
    simpa using constantPolynomial_mem_span R (Fin.elim0 : Fin 0 → Fin 2)

/-- The boundary polynomials (90)–(91) span the full specialization in (96). -/
theorem secondAxisSpan_eq_top : V = ⊤ :=
  secondAxisSpan_eq_top_of_pureVertical R (specializationMonomial_mem_secondAxisSpan_pureVertical R)

end QtSelection.Geometry.Polygraph.RankTwo
