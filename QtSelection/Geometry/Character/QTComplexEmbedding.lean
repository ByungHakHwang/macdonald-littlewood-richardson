module

public import QtSelection.Hook
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Classification

import Mathlib.Analysis.Complex.Cardinality
import Mathlib.SetTheory.Cardinal.Rat

/-!
# A complex realization of the two Macdonald parameters
-/

@[expose] public section

noncomputable section

open Cardinal
open scoped Cardinal

namespace QtSelection.Geometry.Character

/-- The rationals admit two algebraically independent complex parameters. -/
theorem exists_complexIndependentPair :
    ∃ z : Fin 2 → ℂ, AlgebraicIndependent ℚ z := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hC : ℵ₀ < #ℂ := mk_complex ▸ aleph0_lt_continuum
  have hsCard : #s = #ℂ :=
    (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs mkRat.le hC).symm
  have h : #(Fin 2) ≤ #s := by
    rw [hsCard, mk_complex, mk_fin]
    exact (natCast_lt_aleph0.trans aleph0_lt_continuum).le
  obtain ⟨i⟩ := (Cardinal.le_def (Fin 2) s).mp h
  exact ⟨_, hs.1.comp i i.injective⟩

/-- A pair of algebraically independent complex parameters over the rationals. -/
def qtComplexParameters : Fin 2 → ℂ := Classical.choose exists_complexIndependentPair

theorem qtComplexParameters_independent : AlgebraicIndependent ℚ qtComplexParameters :=
  Classical.choose_spec exists_complexIndependentPair

/-- The embedding of the Macdonald coefficient field obtained by evaluating
its two indeterminates at algebraically independent complex numbers. -/
def qtComplexEmbedding : QTField →+* ℂ :=
  IsFractionRing.lift (algebraicIndependent_iff_injective_aeval.mp qtComplexParameters_independent)

@[simp]
theorem qtComplexEmbedding_polynomial (p : QTPolynomial) :
    qtComplexEmbedding (algebraMap QTPolynomial QTField p) = MvPolynomial.aeval qtComplexParameters p :=
  IsFractionRing.lift_algebraMap _ p

@[simp]
theorem qtComplexEmbedding_q : qtComplexEmbedding qParameter = qtComplexParameters 0 := by
  rw [qParameter, qtComplexEmbedding_polynomial, qPolynomial, MvPolynomial.aeval_X]

@[simp]
theorem qtComplexEmbedding_t : qtComplexEmbedding tParameter = qtComplexParameters 1 := by
  rw [tParameter, qtComplexEmbedding_polynomial, tPolynomial, MvPolynomial.aeval_X]

end QtSelection.Geometry.Character
