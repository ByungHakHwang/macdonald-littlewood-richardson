import PartitionDivision.TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Branching

/-!
# Schur polynomials under prefix specialization
-/

noncomputable section

open MvPolynomial

namespace QtSelection.LR

variable (R : Type*) [CommSemiring R]

/-- Keep the first (n) variables of a finite alphabet and set the
remaining variables to zero. -/
def prefixSchurSpecialization (n N : ℕ) :
    MvPolynomial (Fin N) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval fun i : Fin N ↦ if h : i.val < n then X (⟨i.val, h⟩ : Fin n) else 0

@[simp]
theorem prefixSchurSpecialization_X (n N : ℕ) (i : Fin N) :
    prefixSchurSpecialization R n N (X i) =
      if h : i.val < n then X (⟨i.val, h⟩ : Fin n) else 0 :=
  aeval_X _ _

private theorem prefixSchurSpecialization_self (n : ℕ) :
    prefixSchurSpecialization R n n = AlgHom.id R (MvPolynomial (Fin n) R) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [prefixSchurSpecialization_X, dite_eq_left i.isLt]
  rfl

private theorem prefixSchurSpecialization_succ (n N : ℕ) (h : n ≤ N) :
    prefixSchurSpecialization R n (N + 1) =
      (prefixSchurSpecialization R n N).comp
        (aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0)) := by
  apply MvPolynomial.algHom_ext
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [prefixSchurSpecialization_X, AlgHom.comp_apply, aeval_X, Fin.snoc_last, map_zero]
    exact dite_eq_right (Nat.not_lt.mpr h)
  · rw [prefixSchurSpecialization_X, AlgHom.comp_apply, aeval_X, Fin.snoc_castSucc,
      prefixSchurSpecialization_X]
    rfl

/-- Finite Schur stability under arbitrary extension by zero variables. -/
theorem prefixSchurSpecialization_diagramSchurPoly (n N : ℕ) (h : n ≤ N) (μ : YoungDiagram) :
    prefixSchurSpecialization R n N (TauCeti.diagramSchurPoly N R μ) =
      TauCeti.diagramSchurPoly n R μ := by
  induction N, h using Nat.le_induction with
  | base => rw [prefixSchurSpecialization_self, AlgHom.id_apply]
  | succ N h ih =>
    rw [prefixSchurSpecialization_succ R n N h, AlgHom.comp_apply,
      TauCeti.aeval_snoc_zero_diagramSchurPoly, ih]

end QtSelection.LR
