import QtSelection.Geometry.Polygraph.SpecialArrangementEliminationBoundary
import QtSelection.Geometry.Polygraph.ZeroAddedBasis

/-!
# Exact elimination on an ordered section

A monomial in the horizontal coordinates is a bounded leading coefficient
of a special arrangement relation exactly when fewer than the given number
of eligible labels avoid its support. This is the single-assignment algebra
used in the unique-section case of Haiman's Lemma 4.9.5.
-/

noncomputable section


namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι κ : Type*) [DecidableEq ι] [Unique (κ → ι)]

local notation "V" => VerticalRing R ι
local notation "basis" => uniqueSectionHorizontalBasis R ι κ

private theorem eraseHorizontal_singleton_uniqueSectionHorizontalBasis {j : ι} {e : ι →₀ ℕ}
    (he : j ∈ e.support) : eraseHorizontal R ι {j} (restrict R ι κ default (basis e)) = 0 := by
  apply (orderedCoordinateAxesEquiv R ι).injective
  rw [map_zero, orderedCoordinateAxesEquiv_eraseHorizontal]
  change eraseHorizontalPolynomial R ι {j} (uniqueSectionCoordinateAxesEquiv R ι κ (basis e)) = 0
  have h : uniqueSectionCoordinateAxesEquiv R ι κ (basis e) = MvPolynomial.monomial e 1 := by
    simp [uniqueSectionHorizontalBasis]
  rw [h, eraseHorizontalPolynomial_monomial, ite_eq_right]
  exact fun h ↦ Finset.disjoint_left.mp h (Finset.mem_singleton_self j) he

/-- The product over the eligible labels outside the support of an erased
horizontal monomial is a relation after multiplication by that monomial. -/
theorem specialArrangement_singleSection_monomialRelation_mem (original : Finset ι) (e : ι →₀ ℕ) :
    Polynomial.C (basis e) * specialArrangementMonicRelation R ι κ (original \ e.support) ∈
      specialArrangementIdeal R ι κ original ∅ := by
  apply (mem_specialArrangementIdeal_iff R ι κ original ∅ _).mpr
  intro s
  rw [map_mul]
  by_cases hj : s.val.2 ∈ e.support
  · have h := eraseHorizontal_singleton_uniqueSectionHorizontalBasis R ι κ hj
    have hf : s.val.1 = default := Unique.eq_default _
    rw [← hf] at h
    change (Polynomial.C (basis e)).eval₂
      ((eraseHorizontal R ι {s.val.2}).comp (restrict R ι κ s.val.1)).toRingHom _ * _ = 0
    rw [Polynomial.eval₂_C]
    change eraseHorizontal R ι {s.val.2} (restrict R ι κ s.val.1 (basis e)) * _ = 0
    rw [h, zero_mul]
  · let t : SpecialArrangementSection ι κ (original \ e.support) ∅ :=
      ⟨s.val, Finset.mem_sdiff.mpr ⟨s.property.1, hj⟩, s.property.2⟩
    have h := (mem_specialArrangementIdeal_iff R ι κ (original \ e.support) ∅ _).mp
      (specialArrangementMonicRelation_mem R ι κ (original \ e.support) ∅) t
    change specialArrangementEval R ι κ s.val.1 s.val.2
      (specialArrangementMonicRelation R ι κ (original \ e.support)) = 0 at h
    rw [h, mul_zero]

/-- On a single assignment section, every partial elimination ideal is the
corresponding horizontal coordinate-cut arrangement ideal. -/
theorem specialArrangement_partialEliminationIdeal_eq_singleSection [IsDomain R]
    (m : ℕ) (original : Finset ι) :
    partialEliminationIdeal (specialArrangementIdeal R ι κ original ∅) m =
      arrangementIdeal R ι κ m original ∅ := by
  apply le_antisymm (specialArrangement_partialEliminationIdeal_le R ι κ m original ∅)
  change (arrangementIdeal R ι κ m original ∅).restrictScalars V ≤
    (partialEliminationIdeal (specialArrangementIdeal R ι κ original ∅) m).restrictScalars V
  rw [arrangementIdeal_empty_added_common_basis]
  apply Submodule.span_le.mpr
  rintro _ ⟨e, he, rfl⟩
  change (original \ e.support).card < m at he
  let f := specialArrangementMonicRelation R ι κ (original \ e.support)
  have hd : f.natDegree + 1 ≤ m :=
    Nat.succ_le_of_lt ((specialArrangementMonicRelation_natDegree_le R ι κ _).trans_lt he)
  change basis e ∈ partialEliminationIdeal (specialArrangementIdeal R ι κ original ∅) m
  apply monotone_partialEliminationIdeal _ hd
  apply mem_partialEliminationIdeal_succ.mpr
  refine ⟨Polynomial.C (basis e) * f,
    specialArrangement_singleSection_monomialRelation_mem R ι κ original e,
    Polynomial.natDegree_C_mul_le _ _, ?_⟩
  rw [Polynomial.coeff_C_mul, (specialArrangementMonicRelation_monic R ι κ _).coeff_natDegree, mul_one]

end QtSelection.Geometry.Polygraph
