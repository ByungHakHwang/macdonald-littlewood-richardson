import QtSelection.Geometry.Polygraph.SpecialArrangementEliminationBoundary
import QtSelection.Geometry.Polygraph.AllHorizontalCoordinates

/-!
# Rank-two special arrangements

Haiman's Lemma 4.9.4 holds for any given eligible original labels and excluded
old additional labels. The nontrivial case uses the linear relations of Haiman's equation (121).
-/

noncomputable section


namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (κ : Type*)

local notation "A" => CoordinateRing R (Fin 2) κ
local notation "q" => Ideal.Quotient.mk (relations R (Fin 2) κ)
local notation "x" => fun i : Fin 2 ↦ q (MvPolynomial.X (Sum.inl (i, false)))
local notation "y" => fun i : Fin 2 ↦ q (MvPolynomial.X (Sum.inl (i, true)))
local notation "a" => fun i : κ ↦ q (MvPolynomial.X (Sum.inr (i, false)))
local notation "b" => fun i : κ ↦ q (MvPolynomial.X (Sum.inr (i, true)))

private def specialLinear (u v : A) : Polynomial A := Polynomial.C u * Polynomial.X + Polynomial.C v

private theorem specialLinear_natDegree_le (u v : A) : (specialLinear R κ u v).natDegree ≤ 1 := by
  apply Polynomial.natDegree_add_le_of_degree_le
  · exact Polynomial.natDegree_mul_le_of_le (by simp) Polynomial.natDegree_X_le
  · simp

private theorem specialLinear_coeff (u v : A) : (specialLinear R κ u v).coeff 1 = u := by
  simp [specialLinear, Polynomial.coeff_mul_X]

private theorem specialArrangementEval_linear (f : κ → Fin 2) (j : Fin 2) (u v : A) :
    specialArrangementEval R (Fin 2) κ f j (specialLinear R κ u v) =
      eraseHorizontal R (Fin 2) {j} (restrict R (Fin 2) κ f u) * MvPolynomial.X (j, true) +
        eraseHorizontal R (Fin 2) {j} (restrict R (Fin 2) κ f v) := by
  simp [specialArrangementEval, specialLinear]

private theorem mem_partialEliminationIdeal_two_of_linear {original : Finset (Fin 2)}
    {added : Finset κ} {u v : A}
    (h : specialLinear R κ u v ∈ specialArrangementIdeal R (Fin 2) κ original added) :
    u ∈ partialEliminationIdeal (specialArrangementIdeal R (Fin 2) κ original added) 2 :=
  mem_partialEliminationIdeal_succ.mpr
    ⟨specialLinear R κ u v, h, specialLinear_natDegree_le R κ u v, specialLinear_coeff R κ u v⟩

private theorem specialArrangement_originalLinear_mem (i : Fin 2) (original : Finset (Fin 2))
    (added : Finset κ) :
    specialLinear R κ (x i) (-((x i) * (y (1 - i)))) ∈
      specialArrangementIdeal R (Fin 2) κ original added := by
  apply (mem_specialArrangementIdeal_iff R (Fin 2) κ original added _).mpr
  intro s
  rw [specialArrangementEval_linear]
  rcases fin_two_cases i with hi | hi <;>
    rcases fin_two_cases s.val.2 with hj | hj <;>
    simp [hi, hj]

private theorem specialArrangement_addedLinear_mem (i : κ) (original : Finset (Fin 2))
    (added : Finset κ) :
    specialLinear R κ (a i) (((b i) - (y 1)) * (x 0) - (a i) * (y 0)) ∈
      specialArrangementIdeal R (Fin 2) κ original added := by
  apply (mem_specialArrangementIdeal_iff R (Fin 2) κ original added _).mpr
  intro s
  rw [specialArrangementEval_linear]
  rcases fin_two_cases s.val.2 with hj | hj <;>
    rcases fin_two_cases (s.val.1 i) with hf | hf <;>
    simp [hj, hf]
  ring

private theorem specialArrangement_partialEliminationIdeal_two_eq_top_of_added_nonempty
    (original : Finset (Fin 2)) {added : Finset κ} (h : added.Nonempty) :
    partialEliminationIdeal (specialArrangementIdeal R (Fin 2) κ original added) 2 = ⊤ := by
  obtain ⟨i, hi⟩ := h
  apply Ideal.eq_top_of_isUnit_mem _ _ isUnit_one
  apply mem_partialEliminationIdeal_two_of_linear R κ (v := b i - y 0 - y 1)
  apply (mem_specialArrangementIdeal_iff R (Fin 2) κ original added _).mpr
  intro s
  have hne : s.val.1 i ≠ s.val.2 := fun h ↦ s.property.2 (h ▸ Finset.mem_image_of_mem _ hi)
  rw [specialArrangementEval_linear]
  rcases fin_two_cases s.val.2 with hj | hj <;>
    rcases fin_two_cases (s.val.1 i) with hf | hf
  · exact (hne (hf.trans hj.symm)).elim
  · simp [hj, hf]
  · simp [hj, hf]
  · exact (hne (hf.trans hj.symm)).elim

private theorem eraseHorizontal_univ_finTwo :
    eraseHorizontal R (Fin 2) Finset.univ = eraseAllOrderedHorizontal R (Fin 2) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, c⟩
  cases c <;> simp [eraseAllOrderedHorizontal]

private theorem arrangementIdeal_two_univ_empty_le_allHorizontal :
    arrangementIdeal R (Fin 2) κ 2 Finset.univ ∅ ≤ allHorizontalCoordinatesIdeal R (Fin 2) κ := by
  intro p hp
  rw [allHorizontalCoordinatesIdeal_eq_iInf]
  apply Ideal.mem_iInf.mpr
  intro f
  let s : ArrangementSection (Fin 2) κ 2 Finset.univ ∅ := ⟨(f, Finset.univ), by simp⟩
  have h := (mem_arrangementIdeal_iff R (Fin 2) κ 2 Finset.univ ∅ p).mp hp s
  change eraseHorizontal R (Fin 2) Finset.univ (restrict R (Fin 2) κ f p) = 0 at h
  rw [eraseHorizontal_univ_finTwo R] at h
  exact h

private theorem allHorizontal_le_specialArrangement_partialEliminationIdeal_two
    (original : Finset (Fin 2)) (added : Finset κ) :
    allHorizontalCoordinatesIdeal R (Fin 2) κ ≤
      partialEliminationIdeal (specialArrangementIdeal R (Fin 2) κ original added) 2 := by
  apply Ideal.span_le.mpr
  rintro p ⟨i, rfl⟩
  cases i with
  | inl i =>
    change x i ∈ _
    exact mem_partialEliminationIdeal_two_of_linear R κ
      (specialArrangement_originalLinear_mem R κ i original added)
  | inr i =>
    change a i ∈ _
    exact mem_partialEliminationIdeal_two_of_linear R κ
      (specialArrangement_addedLinear_mem R κ i original added)

/-- Haiman's Lemma 4.9.4 for two original labels. -/
theorem specialArrangement_partialEliminationIdeal_eq_rankTwo [IsDomain R]
    (m : ℕ) (original : Finset (Fin 2)) (added : Finset κ) :
    partialEliminationIdeal (specialArrangementIdeal R (Fin 2) κ original added) m =
      arrangementIdeal R (Fin 2) κ m original added := by
  by_cases hm : 2 < m
  · have hc : original.card ≤ 2 := by
      simpa using Finset.card_le_card (Finset.subset_univ original)
    rw [specialArrangement_partialEliminationIdeal_eq_top_of_card_lt R (Fin 2) κ m original added
      (hc.trans_lt hm), arrangementIdeal_eq_top_of_card_lt R (Fin 2) κ m original added (hc.trans_lt hm)]
  · interval_cases m
    · simp
    · exact specialArrangement_partialEliminationIdeal_one R (Fin 2) κ original added
    · apply le_antisymm (specialArrangement_partialEliminationIdeal_le R (Fin 2) κ 2 original added)
      by_cases ho : original = Finset.univ
      · subst original
        by_cases ha : added = ∅
        · subst added
          exact (arrangementIdeal_two_univ_empty_le_allHorizontal R κ).trans
            (allHorizontal_le_specialArrangement_partialEliminationIdeal_two R κ Finset.univ ∅)
        · rw [specialArrangement_partialEliminationIdeal_two_eq_top_of_added_nonempty R κ _
            (Finset.nonempty_iff_ne_empty.mpr ha)]
          exact le_top
      · have hc : original.card < 2 := by
          by_contra! hc
          exact ho (Finset.eq_of_subset_of_card_le (Finset.subset_univ original) (by simpa using hc))
        rw [specialArrangement_partialEliminationIdeal_eq_top_of_card_lt R (Fin 2) κ 2 original added hc]
        exact le_top

end QtSelection.Geometry.Polygraph
