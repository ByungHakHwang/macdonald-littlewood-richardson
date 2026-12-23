module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Finsupp.Order
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Finite multivariate quotients from leading pure powers
-/

public section

namespace QtSelection.Geometry.Punctual

open MvPolynomial

variable {ι : Type*}

private def exponentDegree (a : ι →₀ ℕ) : ℕ := a.sum fun _ m ↦ m

private theorem exponentDegree_add (a b : ι →₀ ℕ) :
    exponentDegree (a + b) = exponentDegree a + exponentDegree b :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private theorem exponentDegree_single (i : ι) (d : ℕ) :
    exponentDegree (Finsupp.single i d) = d := Finsupp.sum_single_index (by rfl)

variable {R : Type*} [Fintype ι] [CommRing R]

/-- A quotient of a finite-variable polynomial ring is a finite module over
the coefficient ring if each variable's chosen power can be replaced by a
polynomial of total degree smaller than that power. -/
theorem finite_quotient_of_powers_eq_lower_totalDegree
    (I : Ideal (MvPolynomial ι R)) (d : ι → ℕ) (g : ι → MvPolynomial ι R)
    (hdeg : ∀ i, (g i).totalDegree < d i)
    (hrel : ∀ i, Ideal.Quotient.mk I (X i ^ d i) = Ideal.Quotient.mk I (g i)) :
    Module.Finite R (MvPolynomial ι R ⧸ I) := by
  classical
  let q := Ideal.Quotient.mkₐ R I
  let b (f : ∀ i, Fin (d i)) := q (monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (f i : ℕ)) (1 : R))
  let B := Submodule.span R (Set.range b)
  have hmon : ∀ (a : ι →₀ ℕ) (c : R), q (monomial a c) ∈ B := by
    intro a
    induction a using WellFounded.induction (measure exponentDegree).wf with
    | h a ih =>
      intro c
      by_cases hsmall : ∀ i, a i < d i
      · let f (i : ι) : Fin (d i) := ⟨a i, hsmall i⟩
        have hmem : q (monomial a 1) ∈ B := by
          have hb : b f = q (monomial a 1) := by
            simp only [b, f, Finsupp.equivFunOnFinite_symm_coe]
          rw [← hb]
          exact Submodule.subset_span ⟨f, rfl⟩
        rw [← mul_one c, ← C_mul_monomial, map_mul,
          show q (C c) = algebraMap R (MvPolynomial ι R ⧸ I) c from q.commutes c,
          ← Algebra.smul_def]
        exact B.smul_mem c hmem
      · push Not at hsmall
        obtain ⟨i, hi⟩ := hsmall
        let a' := a - Finsupp.single i (d i)
        have ha' : a' + Finsupp.single i (d i) = a :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
        have hmeasure : exponentDegree a' + d i = exponentDegree a := by
          rw [← exponentDegree_single i (d i), ← exponentDegree_add, ha']
        have hreplace : q (monomial a c) = q (monomial a' c * g i) := by
          rw [← ha', monomial_add_single, map_mul, map_mul]
          exact congrArg (q (monomial a' c) * ·) (hrel i)
        rw [hreplace, (g i).as_sum, Finset.mul_sum, map_sum]
        refine Submodule.sum_mem B fun v hv ↦ ?_
        rw [monomial_mul_monomial]
        apply ih (a' + v) ?_ (c * (g i).coeff v)
        change exponentDegree (a' + v) < exponentDegree a
        have hv' : exponentDegree v < d i := (le_totalDegree hv).trans_lt (hdeg i)
        rw [exponentDegree_add, ← hmeasure]
        exact Nat.add_lt_add_left hv' _
  have hB : B = ⊤ := by
    refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective R I x
    rw [p.as_sum, map_sum]
    exact Submodule.sum_mem B fun a _ ↦ hmon a (p.coeff a)
  have hFG : B.FG := Submodule.fg_span (Set.finite_range b)
  exact Module.finite_def.mpr (hB ▸ hFG)

end QtSelection.Geometry.Punctual
