module

public import QtSelection.Geometry.CycleForm
public import Mathlib.Data.Multiset.Filter

/-!
# Allocation of the points of a characteristic cycle

If a function separates the support of two prescribed multisets, it determines
the allocation of all occurrences in an equal sum of two other multisets.
-/

@[expose] public section

namespace QtSelection.Geometry.CycleForm

/-- Separation of the two prescribed supports recovers both blocks, including
their multiplicities, from the total multiset and the values in each block. -/
theorem eq_blocks_of_add_eq_of_value_separated {α β : Type*} (f : α → β)
    {C₁ C₂ D₁ D₂ : Multiset α} (hadd : C₁ + C₂ = D₁ + D₂)
    (hsep : ∀ p ∈ D₁, ∀ q ∈ D₂, f p ≠ f q)
    (h₁ : ∀ p ∈ C₁, ∃ q ∈ D₁, f p = f q)
    (h₂ : ∀ p ∈ C₂, ∃ q ∈ D₂, f p = f q) : C₁ = D₁ ∧ C₂ = D₂ := by
  classical
  have hsubset : ∀ p ∈ C₁, p ∈ D₁ := by
    intro p hp
    have hpTotal : p ∈ D₁ + D₂ := hadd ▸ Multiset.mem_add.mpr (Or.inl hp)
    rcases Multiset.mem_add.mp hpTotal with hp₁ | hp₂
    · exact hp₁
    · obtain ⟨q, hq, heq⟩ := h₁ p hp
      exact (hsep q hq p hp₂ heq.symm).elim
  have hC₂ : ∀ p ∈ C₂, p ∉ D₁ := by
    intro p hp hp₁
    obtain ⟨q, hq, heq⟩ := h₂ p hp
    exact hsep p hp₁ q hq heq
  have hD₂ : ∀ p ∈ D₂, p ∉ D₁ := by
    intro p hp₂ hp₁
    exact hsep p hp₁ p hp₂ rfl
  have hfilter := congrArg (Multiset.filter fun p => p ∈ D₁) hadd
  have hleft : C₁ = D₁ := by
    simpa only [Multiset.filter_add, Multiset.filter_eq_self.mpr hsubset,
      Multiset.filter_eq_nil.mpr hC₂, Multiset.filter_eq_self.mpr (fun _ hp => hp),
      Multiset.filter_eq_nil.mpr hD₂, add_zero] using hfilter
  rw [hleft] at hadd
  exact ⟨hleft, add_left_cancel hadd⟩

variable {R : Type*} [CommRing R]

/-- Adding effective cycles multiplies their characteristic polynomials. -/
theorem cyclePolynomial_add (D₁ D₂ : Multiset (R × R)) :
    cyclePolynomial (D₁ + D₂) = cyclePolynomial D₁ * cyclePolynomial D₂ := by
  simp only [cyclePolynomial, Multiset.map_add, Multiset.prod_add]

/-- The degree in the characteristic variable counts occurrences in the cycle. -/
theorem natDegree_cyclePolynomial [Nontrivial R] (D : Multiset (R × R)) :
    (cyclePolynomial D).natDegree = D.card := by
  simpa only [cyclePolynomial, Multiset.map_map, Function.comp_def, Multiset.card_map] using
    Polynomial.natDegree_multiset_prod_X_sub_C_eq_card (D.map linearForm)

/-- The cycle given by a pair of endomorphisms has the dimension of their space. -/
theorem card_eq_of_form_eq_cyclePolynomial [Nontrivial R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x y : Matrix ι ι R} {D : Multiset (R × R)}
    (h : form x y = cyclePolynomial D) : D.card = Fintype.card ι := by
  rw [← natDegree_cyclePolynomial, ← h, form, Matrix.charpoly_natDegree_eq_dim]

/-- The characteristic cycle of a finite free algebra has its rank. -/
theorem card_eq_of_formOfAlgebra_eq_cyclePolynomial [Nontrivial R] {ι A : Type*} [Fintype ι]
    [DecidableEq ι] [CommRing A] [Algebra R A] {B : Module.Basis ι R A} {x y : A}
    {D : Multiset (R × R)} (h : formOfAlgebra B x y = cyclePolynomial D) :
    D.card = Fintype.card ι :=
  card_eq_of_form_eq_cyclePolynomial h

end QtSelection.Geometry.CycleForm
