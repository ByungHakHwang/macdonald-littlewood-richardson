import QtSelection.Geometry.Polygraph.CoordinateRing
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Polynomial coordinates adjoining a reduced coefficient cut
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (σ : Type*)

local notation "P" => MvPolynomial σ R

/-- The ideal of the designated polynomial variables. -/
def polynomialVariableIdeal (s : Set σ) : Ideal P :=
  Ideal.span (X '' s)

private def erasePolynomialVariables (s : Set σ) : P →ₐ[R] P := by
  classical
  exact aeval fun i ↦ if i ∈ s then 0 else X i

private theorem quotient_comp_erasePolynomialVariables (s : Set σ) (J : Ideal P)
    (hJ : polynomialVariableIdeal R σ s ≤ J) :
    (Ideal.Quotient.mkₐ R J).comp (erasePolynomialVariables R σ s) = Ideal.Quotient.mkₐ R J := by
  classical
  apply algHom_ext
  intro i
  change Ideal.Quotient.mk J (erasePolynomialVariables R σ s (X i)) = Ideal.Quotient.mk J (X i)
  simp only [erasePolynomialVariables, aeval_X]
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi, map_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr (hJ (Ideal.subset_span ⟨i, hi, rfl⟩))).symm
  · rw [ite_eq_right hi]

theorem ker_polynomialCoefficientQuotient (I : Ideal R) :
    RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk I) :
      P →+* MvPolynomial σ (R ⧸ I)) = I.map (C : R →+* P) := by
  apply le_antisymm
  · intro p hp
    have h : MvPolynomial.map (Ideal.Quotient.mk I) p = 0 := hp
    have hCoeff (d : σ →₀ ℕ) : p.coeff d ∈ I := by
      have hd := congrArg (fun q : MvPolynomial σ (R ⧸ I) ↦ q.coeff d) h
      rw [coeff_map, AddMonoidAlgebra.coeff_zero] at hd
      exact Ideal.Quotient.eq_zero_iff_mem.mp hd
    rw [p.as_sum]
    apply Ideal.sum_mem
    intro d _
    rw [← mul_one (p.coeff d), ← C_mul_monomial]
    exact (I.map (C : R →+* P)).mul_mem_right _ (Ideal.mem_map_of_mem _ (hCoeff d))
  · apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change MvPolynomial.map (Ideal.Quotient.mk I) (C r : P) = 0
    rw [map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]

/-- Extending a coefficient ideal imposes that ideal on every polynomial coefficient. -/
theorem mem_polynomialCoefficientIdeal_iff (I : Ideal R) (p : P) :
    p ∈ I.map (C : R →+* P) ↔ ∀ d : σ →₀ ℕ, p.coeff d ∈ I := by
  rw [← ker_polynomialCoefficientQuotient]
  constructor
  · intro hp d
    have h : MvPolynomial.map (Ideal.Quotient.mk I) p = 0 := hp
    have hd := congrArg (fun q : MvPolynomial σ (R ⧸ I) ↦ q.coeff d) h
    rw [coeff_map, AddMonoidAlgebra.coeff_zero] at hd
    exact Ideal.Quotient.eq_zero_iff_mem.mp hd
  · intro hp
    change MvPolynomial.map (Ideal.Quotient.mk I) p = 0
    apply MvPolynomial.ext
    intro d
    rw [coeff_map, AddMonoidAlgebra.coeff_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hp d)

private theorem coefficientQuotient_comp_erasePolynomialVariables (s : Set σ) (I : Ideal R) :
    (MvPolynomial.map (Ideal.Quotient.mk I)).comp (erasePolynomialVariables R σ s).toRingHom =
      (erasePolynomialVariables (R ⧸ I) σ s).toRingHom.comp (MvPolynomial.map (Ideal.Quotient.mk I)) := by
  classical
  apply MvPolynomial.ringHom_ext
  · intro r
    have h : erasePolynomialVariables R σ s (C r) = C r :=
      (erasePolynomialVariables R σ s).commutes r
    have h' : erasePolynomialVariables (R ⧸ I) σ s (C (Ideal.Quotient.mk I r)) =
        C (Ideal.Quotient.mk I r) := (erasePolynomialVariables (R ⧸ I) σ s).commutes _
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, h, map_C, h']
  · intro i
    change MvPolynomial.map (Ideal.Quotient.mk I) (erasePolynomialVariables R σ s (X i)) =
      erasePolynomialVariables (R ⧸ I) σ s (MvPolynomial.map (Ideal.Quotient.mk I) (X i))
    rw [map_X]
    by_cases hi : i ∈ s <;> simp [erasePolynomialVariables, hi]

/-- Killing designated variables and imposing a radical ideal on the coefficients
defines a reduced polynomial-coordinate subspace over the coefficient quotient. -/
theorem polynomialVariableIdeal_sup_coeff_isRadical (s : Set σ) (I : Ideal R)
    (hI : I.IsRadical) : (polynomialVariableIdeal R σ s ⊔ I.map (C : R →+* P)).IsRadical := by
  classical
  let J := polynomialVariableIdeal R σ s ⊔ I.map (C : R →+* P)
  let e := erasePolynomialVariables R σ s
  let e' := erasePolynomialVariables (R ⧸ I) σ s
  let f : P →+* MvPolynomial σ (R ⧸ I) := MvPolynomial.map (Ideal.Quotient.mk I)
  have hKer : RingHom.ker (f.comp e.toRingHom) = J := by
    apply le_antisymm
    · intro p hp
      have hm : e p ∈ RingHom.ker f := hp
      rw [show RingHom.ker f = I.map (C : R →+* P) from ker_polynomialCoefficientQuotient R σ I] at hm
      have hEm : e p ∈ J := (le_sup_right : I.map (C : R →+* P) ≤ J) hm
      have he : Ideal.Quotient.mk J (e p) = Ideal.Quotient.mk J p :=
        DFunLike.congr_fun (quotient_comp_erasePolynomialVariables R σ s J le_sup_left) p
      exact Ideal.Quotient.eq_zero_iff_mem.mp (he.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hEm))
    · apply sup_le
      · apply Ideal.span_le.mpr
        rintro _ ⟨i, hi, rfl⟩
        change f (erasePolynomialVariables R σ s (X i)) = 0
        simp [erasePolynomialVariables, hi]
      · rw [← show RingHom.ker f = I.map (C : R →+* P) from ker_polynomialCoefficientQuotient R σ I]
        intro p hp
        change (f.comp e.toRingHom) p = 0
        rw [show f.comp e.toRingHom = e'.toRingHom.comp f from
          coefficientQuotient_comp_erasePolynomialVariables R σ s I]
        change e' (f p) = 0
        have hz : f p = 0 := hp
        rw [hz, map_zero]
  change J.IsRadical
  rw [← hKer]
  let : IsReduced (R ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).mp hI
  intro p hp
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hp
  change (f.comp e.toRingHom) p = 0
  apply IsNilpotent.eq_zero
  refine ⟨n, ?_⟩
  rwa [← map_pow]

end QtSelection.Geometry.Polygraph
