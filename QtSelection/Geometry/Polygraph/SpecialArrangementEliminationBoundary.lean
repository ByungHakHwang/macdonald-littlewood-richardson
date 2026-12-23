import QtSelection.Geometry.Polygraph.SpecialArrangement

/-!
# Boundary partial elimination ideals of special arrangements

The first elimination ideal is the ideal of the union of the images of the
individual sections. Beyond the degree of the monic relation, the partial
elimination ideal is the unit ideal.
-/

noncomputable section


namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι κ : Type*) [DecidableEq ι]

local notation "A" => CoordinateRing R ι κ


/-- The first partial elimination ideal is the ideal of the union of section images. -/
theorem specialArrangement_partialEliminationIdeal_one [IsDomain R]
    (original : Finset ι) (added : Finset κ) :
    partialEliminationIdeal (specialArrangementIdeal R ι κ original added) 1 =
      arrangementIdeal R ι κ 1 original added := by
  apply le_antisymm (specialArrangement_partialEliminationIdeal_le R ι κ 1 original added)
  intro a ha
  apply mem_partialEliminationIdeal_succ.mpr
  refine ⟨Polynomial.C a, ?_, by simp, Polynomial.coeff_C_zero⟩
  apply (mem_specialArrangementIdeal_iff R ι κ original added _).mpr
  intro s
  let t : ArrangementSection ι κ 1 original added :=
    ⟨(s.val.1, {s.val.2}), Finset.singleton_subset_iff.mpr s.property.1,
      Finset.disjoint_singleton_left.mpr s.property.2, by simp⟩
  have h := (mem_arrangementIdeal_iff R ι κ 1 original added _).mp ha t
  change (Polynomial.C a).eval₂
    ((eraseHorizontal R ι {s.val.2}).comp (restrict R ι κ s.val.1)).toRingHom _ = 0
  rw [Polynomial.eval₂_C]
  exact h

omit [DecidableEq ι] in
theorem specialArrangementMonicRelation_natDegree_le (original : Finset ι) :
    (specialArrangementMonicRelation R ι κ original).natDegree ≤ original.card := by
  let f (j : ι) : Polynomial A := Polynomial.X - Polynomial.C
    (originalCoordinates R ι κ (MvPolynomial.X (j, true)))
  have h (j : ι) : (f j).natDegree ≤ 1 :=
    Polynomial.natDegree_X_sub_C_le (originalCoordinates R ι κ (MvPolynomial.X (j, true)))
  change (∏ j ∈ original, f j).natDegree ≤ original.card
  calc
    (∏ j ∈ original, f j).natDegree ≤ ∑ j ∈ original, (f j).natDegree :=
      Polynomial.natDegree_prod_le original f
    _ ≤ ∑ _ ∈ original, (1 : ℕ) := Finset.sum_le_sum fun j _ ↦ h j
    _ = original.card := by simp

/-- Elimination beyond the number of eligible original labels gives the unit ideal. -/
theorem specialArrangement_partialEliminationIdeal_eq_top_of_card_lt
    (m : ℕ) (original : Finset ι) (added : Finset κ) (h : original.card < m) :
    partialEliminationIdeal (specialArrangementIdeal R ι κ original added) m = ⊤ := by
  have hd := specialArrangementMonicRelation_natDegree_le R ι κ original
  have htop := partialEliminationIdeal_eq_top_of_monic
    (specialArrangementMonicRelation_mem R ι κ original added)
    (specialArrangementMonicRelation_monic R ι κ original)
  have hm := monotone_partialEliminationIdeal (specialArrangementIdeal R ι κ original added)
    (show (specialArrangementMonicRelation R ι κ original).natDegree + 1 ≤ m from by omega)
  exact top_unique (htop ▸ hm)

end QtSelection.Geometry.Polygraph
