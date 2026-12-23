import QtSelection.LR.Horn.Spectra.PolynomialMapGenericFibers

/-!
# Polynomial removal of solved graph coordinates

When selected source coordinates are determined by polynomial graph
equations, substitute those polynomials before projecting to the
target. A strict dimension bound then excludes that graph image from
a nonempty principal open.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {k σ κ τ : Type*} [Field k] [DecidableEq σ]

/-- The retained source coordinates and auxiliary graph parameters. -/
abbrev PolynomialGraphVariable (A : Finset σ) (κ : Type*) := {i : σ // i ∉ A} ⊕ κ

/-- The source coordinate vector used to evaluate the graph equations. -/
def polynomialGraphValue (A : Finset σ) (x : σ → k) (u : κ → k) :
    PolynomialGraphVariable A κ → k :=
  Sum.elim (fun i ↦ x i.val) u

/-- Substitute a prescribed graph equation for each eliminated variable. -/
def polynomialGraphSubstitution (A : Finset σ)
    (Q : A → MvPolynomial (PolynomialGraphVariable A κ) k) (P : MvPolynomial σ k) :
      MvPolynomial (PolynomialGraphVariable A κ) k :=
  MvPolynomial.bind₁ (fun i ↦ if h : i ∈ A then Q ⟨i,h⟩ else MvPolynomial.X (.inl ⟨i,h⟩)) P

theorem eval_polynomialGraphSubstitution (A : Finset σ)
    (Q : A → MvPolynomial (PolynomialGraphVariable A κ) k)
    (P : MvPolynomial σ k) (x : σ → k) (u : κ → k)
    (h : ∀ i : A, x i.val = MvPolynomial.eval (polynomialGraphValue A x u) (Q i)) :
    MvPolynomial.eval (polynomialGraphValue A x u) (polynomialGraphSubstitution A Q P) =
      MvPolynomial.eval x P := by
  simp only [polynomialGraphSubstitution,MvPolynomial.eval,MvPolynomial.eval₂Hom_bind₁]
  have hx : (fun i : σ ↦ MvPolynomial.eval₂Hom (RingHom.id k) (polynomialGraphValue A x u)
      (if hi : i ∈ A then Q ⟨i,hi⟩ else MvPolynomial.X (.inl ⟨i,hi⟩))) = x := by
    funext i
    by_cases hi : i ∈ A
    · simp only [dite_eq_left hi]
      exact (h ⟨i,hi⟩).symm
    · simp only [dite_eq_right hi,MvPolynomial.eval₂Hom_X',polynomialGraphValue,Sum.elim_inl]
  rw [hx]

/-- If the retained variables and the auxiliary graph coordinates
are fewer than the target coordinates, a nonzero polynomial vanishes
on every target of a point satisfying the graph equations. -/
theorem exists_polynomial_vanishing_on_polynomialGraphImage
    [Fintype σ] [Fintype κ] [Fintype τ]
    (A : Finset σ) (Q : A → MvPolynomial (PolynomialGraphVariable A κ) k)
    (P : τ → MvPolynomial σ k) (hCard : Fintype.card (PolynomialGraphVariable A κ) < Fintype.card τ) :
    ∃ f : MvPolynomial τ k, f ≠ 0 ∧ ∀ (x : σ → k) (u : κ → k),
      (∀ i : A, x i.val = MvPolynomial.eval (polynomialGraphValue A x u) (Q i)) →
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (P i)) f = 0 := by
  obtain ⟨f,hf,hW⟩ := exists_polynomial_vanishing_on_image_of_card_lt
    (fun i ↦ polynomialGraphSubstitution A Q (P i)) hCard
  refine ⟨f,hf,fun x u h ↦ ?_⟩
  have hEval (i : τ) : MvPolynomial.eval (polynomialGraphValue A x u) (polynomialGraphSubstitution A Q (P i)) =
      MvPolynomial.eval x (P i) :=
    eval_polynomialGraphSubstitution A Q (P i) x u h
  rw [← show (fun i ↦ MvPolynomial.eval (polynomialGraphValue A x u)
    (polynomialGraphSubstitution A Q (P i))) = _ from funext hEval]
  exact hW (polynomialGraphValue A x u)

end QtSelection.LR.Horn
