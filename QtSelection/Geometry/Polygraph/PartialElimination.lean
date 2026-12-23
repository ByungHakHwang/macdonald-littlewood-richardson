module

public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Partial elimination ideals

Haiman, *Hilbert schemes, polygraphs and the Macdonald positivity conjecture*,
Definition 4.8.1 and Lemma 4.8.5. The defining coefficient and the product inclusion
work over any commutative coefficient ring.
-/

@[expose] public noncomputable section

namespace QtSelection.Geometry.Polygraph

open Polynomial

variable {R : Type*} [CommRing R]

/-- The partial elimination ideal with index `d + 1` collects the degree-`d`
coefficients of relations of degree at most `d`. The index zero ideal is zero. -/
def partialEliminationIdeal (J : Ideal (Polynomial R)) : ℕ → Ideal R
  | 0 => ⊥
  | d + 1 => ((J.restrictScalars R) ⊓ degreeLE R d).map (lcoeff R d)

@[simp]
theorem partialEliminationIdeal_zero (J : Ideal (Polynomial R)) :
    partialEliminationIdeal J 0 = ⊥ := rfl

theorem mem_partialEliminationIdeal_succ {J : Ideal (Polynomial R)} {d : ℕ} {a : R} :
    a ∈ partialEliminationIdeal J (d + 1) ↔
      ∃ f ∈ J, f.natDegree ≤ d ∧ f.coeff d = a := by
  change (∃ f, (f ∈ J ∧ f ∈ degreeLE R d) ∧ f.coeff d = a) ↔ _
  simp only [mem_degreeLE, ← natDegree_le_iff_degree_le, and_assoc]

/-- Increasing the relation ideal increases every partial elimination ideal. -/
theorem partialEliminationIdeal_mono {J J' : Ideal (Polynomial R)} (h : J ≤ J') (m : ℕ) :
    partialEliminationIdeal J m ≤ partialEliminationIdeal J' m := by
  cases m with
  | zero => exact le_rfl
  | succ d =>
    intro a ha
    obtain ⟨f, hf, hd, rfl⟩ := mem_partialEliminationIdeal_succ.mp ha
    exact mem_partialEliminationIdeal_succ.mpr ⟨f, h hf, hd, rfl⟩

/-- Multiplication by the eliminated variable shifts every bounded relation
up by one degree, so the partial elimination ideals are ascending. -/
theorem monotone_partialEliminationIdeal (J : Ideal (Polynomial R)) :
    Monotone (partialEliminationIdeal J) := by
  apply monotone_nat_of_le_succ
  intro m
  cases m with
  | zero => exact bot_le
  | succ d =>
    intro a ha
    obtain ⟨f, hf, hd, rfl⟩ := mem_partialEliminationIdeal_succ.mp ha
    exact mem_partialEliminationIdeal_succ.mpr
      ⟨f * X, J.mul_mem_right X hf, natDegree_mul_le_of_le hd natDegree_X_le, coeff_mul_X f d⟩

/-- A monic relation of degree `d` makes the `(d + 1)`st partial elimination
ideal the unit ideal. -/
theorem partialEliminationIdeal_eq_top_of_monic {J : Ideal (Polynomial R)}
    {f : Polynomial R} (hf : f ∈ J) (hm : f.Monic) :
    partialEliminationIdeal J (f.natDegree + 1) = ⊤ := by
  apply Ideal.eq_top_of_isUnit_mem _ _ isUnit_one
  exact mem_partialEliminationIdeal_succ.mpr ⟨f, hf, le_rfl, hm.coeff_natDegree⟩

/-- The product inclusion for the scheme-theoretic union, indexed by the
two degrees of the bounded relations. -/
theorem partialEliminationIdeal_mul_le_inf_succ (J J' : Ideal (Polynomial R)) (d e : ℕ) :
    partialEliminationIdeal J (d + 1) * partialEliminationIdeal J' (e + 1) ≤
      partialEliminationIdeal (J ⊓ J') (d + e + 1) := by
  apply Ideal.mul_le.mpr
  intro a ha b hb
  obtain ⟨f, hf, hd, rfl⟩ := mem_partialEliminationIdeal_succ.mp ha
  obtain ⟨g, hg, he, rfl⟩ := mem_partialEliminationIdeal_succ.mp hb
  exact mem_partialEliminationIdeal_succ.mpr
    ⟨f * g, ⟨J.mul_mem_right g hf, J'.mul_mem_left f hg⟩,
      natDegree_mul_le_of_le hd he, coeff_mul_add_eq_of_natDegree_le hd he⟩

end QtSelection.Geometry.Polygraph
