import QtSelection.Geometry.Polygraph.CoordinateAxes

/-!
# The common ideal basis with no specified additional labels

On a single section, a horizontal monomial vanishes on a coordinate
subspace exactly when the set of zeroed labels meets its support.
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

open MvPolynomial

variable (R : Type*) [CommRing R] (ι κ : Type*) [DecidableEq ι]

local notation "V" => VerticalRing R ι
local notation "P" => MvPolynomial ι V
local notation "A" => CoordinateRing R ι κ

theorem eraseHorizontalPolynomial_monomial (T : Finset ι) (e : ι →₀ ℕ) (c : V) :
    eraseHorizontalPolynomial R ι T (monomial e c) =
      if Disjoint T e.support then monomial e c else 0 := by
  classical
  rw [eraseHorizontalPolynomial, aeval_monomial]
  by_cases h : Disjoint T e.support
  · rw [ite_eq_left h, MvPolynomial.monomial_eq]
    congr 1
    unfold Finsupp.prod
    apply Finset.prod_congr rfl
    intro i hi
    have hnot : i ∉ T := fun hit ↦ (Finset.disjoint_left.mp h) hit hi
    change (if i ∈ T then 0 else (X i : P)) ^ e i = (X i : P) ^ e i
    rw [ite_eq_right hnot]
  · rw [ite_eq_right h]
    obtain ⟨i, hi, his⟩ := Finset.not_disjoint_iff.mp h
    have hzero : (∏ j ∈ e.support, (if j ∈ T then 0 else (X j : P)) ^ e j) = 0 := by
      apply Finset.prod_eq_zero his
      rw [ite_eq_left hi, zero_pow (Finsupp.mem_support_iff.mp his)]
    change algebraMap V P c * (∏ j ∈ e.support, (if j ∈ T then 0 else X j) ^ e j) = 0
    rw [hzero, mul_zero]

theorem eraseHorizontalPolynomial_coeff (T : Finset ι) (p : P) (e : ι →₀ ℕ) :
    (eraseHorizontalPolynomial R ι T p).coeff e = if Disjoint T e.support then p.coeff e else 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [eraseHorizontalPolynomial_monomial]
    by_cases h : e = d
    · subst e
      by_cases hd : Disjoint T d.support <;> simp [hd]
    · by_cases hd : Disjoint T d.support <;>
        by_cases he : Disjoint T e.support <;> simp [hd, he, coeff_monomial, Ne.symm h]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    split_ifs <;> simp

variable [Unique (κ → ι)]

private theorem singleSection_eval_eq (m : ℕ) (original : Finset ι)
    (s : ArrangementSection ι κ m original ∅) (p : A) :
    orderedCoordinateAxesEquiv R ι (arrangementSectionEval R ι κ s p) =
      eraseHorizontalPolynomial R ι s.val.2 (uniqueSectionCoordinateAxesEquiv R ι κ p) := by
  change orderedCoordinateAxesEquiv R ι (eraseHorizontal R ι s.val.2 (restrict R ι κ s.val.1 p)) = _
  rw [orderedCoordinateAxesEquiv_eraseHorizontal, Unique.eq_default s.val.1]
  rfl

/-- A function on a single section lies in the arrangement ideal exactly
when every monomial with nonzero coefficient meets every admissible
set of vanishing coordinates. -/
theorem mem_arrangementIdeal_empty_added_iff (m : ℕ) (original : Finset ι) (p : A) :
    p ∈ arrangementIdeal R ι κ m original ∅ ↔
      ∀ e : ι →₀ ℕ, (uniqueSectionCoordinateAxesEquiv R ι κ p).coeff e ≠ 0 →
        (original \ e.support).card < m := by
  let f := uniqueSectionCoordinateAxesEquiv R ι κ p
  rw [mem_arrangementIdeal_iff]
  constructor
  · intro hp e hcoeff
    by_contra! hn
    let T := original \ e.support
    let s : ArrangementSection ι κ m original ∅ :=
      ⟨(default, T), Finset.sdiff_subset, by simp, hn⟩
    have hz := congrArg (orderedCoordinateAxesEquiv R ι) (hp s)
    rw [singleSection_eval_eq R ι κ m original s, map_zero] at hz
    have he := congrArg (fun q : P ↦ q.coeff e) hz
    have hd : Disjoint T e.support := Finset.disjoint_left.mpr fun _ hx hmem ↦
      (Finset.mem_sdiff.mp hx).2 hmem
    change (eraseHorizontalPolynomial R ι T f).coeff e = 0 at he
    rw [eraseHorizontalPolynomial_coeff, ite_eq_left hd] at he
    exact hcoeff he
  · intro hp s
    apply (orderedCoordinateAxesEquiv R ι).injective
    rw [singleSection_eval_eq R ι κ m original s, map_zero]
    apply MvPolynomial.ext
    intro e
    change (eraseHorizontalPolynomial R ι s.val.2 f).coeff e = 0
    rw [eraseHorizontalPolynomial_coeff]
    by_cases hd : Disjoint s.val.2 e.support
    · rw [ite_eq_left hd]
      by_contra hn
      have hs : s.val.2 ⊆ original \ e.support := fun i hi ↦
        Finset.mem_sdiff.mpr ⟨s.property.1 hi, Finset.disjoint_left.mp hd hi⟩
      exact (Nat.not_lt_of_ge (s.property.2.2.trans (Finset.card_le_card hs))) (hp e hn)
    · rw [ite_eq_right hd]

/-- The horizontal monomial basis is a common basis for the arrangement
ideals of a one-section polygraph with an empty specified additional set. -/
theorem arrangementIdeal_empty_added_common_basis (m : ℕ) (original : Finset ι) :
    (arrangementIdeal R ι κ m original ∅ : Submodule A A).restrictScalars V =
      Submodule.span V (uniqueSectionHorizontalBasis R ι κ ''
        {e : ι →₀ ℕ | (original \ e.support).card < m}) := by
  ext p
  rw [(uniqueSectionHorizontalBasis R ι κ).mem_span_image]
  change p ∈ arrangementIdeal R ι κ m original ∅ ↔
    (↑((uniqueSectionHorizontalBasis R ι κ).repr p).support : Set (ι →₀ ℕ)) ⊆
      {e : ι →₀ ℕ | (original \ e.support).card < m}
  rw [mem_arrangementIdeal_empty_added_iff]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_ofPred_eq]
  rfl

end QtSelection.Geometry.Polygraph
