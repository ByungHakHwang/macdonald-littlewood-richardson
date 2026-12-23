import QtSelection.ContentRule.SplitValues

/-!
# Ideals with prescribed generators to first order

We consider ideals over `ℂ[e₁, e₂] / (e₁ ^ 2, e₂ ^ 2)` which contain, for every row of a diagram, a
deformation of the first monomial that is not in the diagram. The terms at `e₁` and `e₂` are given
by two vectors on the rows.
-/

noncomputable section

namespace QtSelection.ContentRule

open MvPolynomial

/-- The deformation of the first monomial after the row `i` of the diagram `μ`. The terms at `e₁`
and `e₂` are given by `z` and `w`, and the term at `e₁ e₂` is `P`. -/
def rowGenerator (μ : YoungDiagram) (L j k : ℕ) (z w : ℤ → ℂ) (P : MvPolynomial (Fin 2) ℂ) (i : ℕ) :
    MvPolynomial (Fin 2) BiDual :=
  X 0 ^ μ.rowLen i * X 1 ^ i -
    C (BiDual.first * algebraMap ℂ BiDual (z i)) * (X 0 ^ (μ.rowLen i - j) * X 1 ^ (i + L)) -
    C (BiDual.second * algebraMap ℂ BiDual (w (i - L - 1))) *
      (X 0 ^ (μ.rowLen i + k - 1) * X 1 ^ (i - L - 1)) +
    C (BiDual.first * BiDual.second) * MvPolynomial.map (algebraMap ℂ BiDual) P

/-- The ideal `I` contains the deformations of the monomials of the rows given by `z`, `w` and `H`,
and `z` and `w` satisfy the equations of tangent vectors. -/
structure IsRowLift (μ : YoungDiagram) (N L j k : ℕ) (z w : ℤ → ℂ)
    (I : Ideal (MvPolynomial (Fin 2) BiDual)) (H : ℕ → MvPolynomial (Fin 2) ℂ) : Prop where
  mem : ∀ i, rowGenerator μ L j k z w (H i) i ∈ I
  left_eq_zero : ∀ i, i < 0 ∨ (N : ℤ) ≤ i → z i = 0
  right_eq_zero : ∀ i, i < 0 ∨ (N : ℤ) ≤ i → w i = 0
  left_short : ∀ i : ℕ, μ.rowLen i < j → z i = 0
  left_eq : ∀ i : ℕ, μ.rowLen i < μ.rowLen (i + L + 1) + j → z i = z (i + 1)
  right_eq : ∀ i : ℕ, μ.rowLen (i + L) + k ≤ μ.rowLen i → w i = w (i - 1)
  bounded : ∃ m, (∀ i, m ≤ i → H i = 0) ∧ ∀ i, ∀ c ∈ (H i).support, c 1 < m

/-- The coefficient `g i` of the term at `e₁ e₂` which moves the row `i + 1` to the row `i`. -/
def secondCoeff (μ : YoungDiagram) (L j k : ℕ) (z w : ℤ → ℂ) (H : ℕ → MvPolynomial (Fin 2) ℂ)
    (i : ℤ) : ℂ :=
  z (i - L) * w (i - L) - if 0 ≤ i ∧ j + 1 ≤ μ.rowLen (i.toNat + 1) + k then
    (H (i.toNat + 1)).coeff
      (Finsupp.single 0 (μ.rowLen (i.toNat + 1) + k - (j + 1)) + Finsupp.single 1 i.toNat) else 0

end QtSelection.ContentRule
