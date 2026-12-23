import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Monic leading terms for an additive weight

An additive weight can single out a monomial without choosing an order
between monomials of equal weight. When each polynomial has a unique
monic term of greatest weight, their product has the same property.
Polynomials whose distinguished exponents are distinct are linearly
independent.
-/

namespace QtSelection.LR.Horn

variable {σ ι R : Type*} [CommSemiring R]

/-- The coefficient of `e` is one, and all other terms have smaller weight. -/
def HasMonicLeadingTerm (w : (σ →₀ ℕ) →+ ℕ) (p : MvPolynomial σ R) (e : σ →₀ ℕ) : Prop :=
  p.coeff e = 1 ∧ ∀ d ∈ p.support, d ≠ e → w d < w e

theorem HasMonicLeadingTerm.weight_le {w : (σ →₀ ℕ) →+ ℕ} {p : MvPolynomial σ R} {e d : σ →₀ ℕ}
    (hp : HasMonicLeadingTerm w p e) (hd : d ∈ p.support) : w d ≤ w e := by
  by_cases h : d = e
  · rw [h]
  · exact (hp.2 d hd h).le

theorem HasMonicLeadingTerm.one (w : (σ →₀ ℕ) →+ ℕ) : HasMonicLeadingTerm w (1 : MvPolynomial σ R) 0 := by
  classical
  refine ⟨by simp, fun d hd hne ↦ ?_⟩
  exact (MvPolynomial.mem_support_iff.mp hd (by simp [MvPolynomial.coeff_one, hne.symm])).elim

theorem HasMonicLeadingTerm.mul {w : (σ →₀ ℕ) →+ ℕ} {p q : MvPolynomial σ R} {e f : σ →₀ ℕ}
    (hp : HasMonicLeadingTerm w p e) (hq : HasMonicLeadingTerm w q f) :
    HasMonicLeadingTerm w (p * q) (e + f) := by
  classical
  have hlt (v : (σ →₀ ℕ) × (σ →₀ ℕ)) (hv : p.coeff v.1 * q.coeff v.2 ≠ 0) (hne : v ≠ (e, f)) :
      w (v.1 + v.2) < w (e + f) := by
    have h₁ := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hv)
    have h₂ := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hv)
    rw [map_add, map_add]
    by_cases he : v.1 = e
    · have hf : v.2 ≠ f := fun hf ↦ hne (Prod.ext he hf)
      exact add_lt_add_of_le_of_lt (hp.weight_le h₁) (hq.2 _ h₂ hf)
    · exact add_lt_add_of_lt_of_le (hp.2 _ h₁ he) (hq.weight_le h₂)
  constructor
  · rw [MvPolynomial.coeff_mul]
    refine (Finset.sum_eq_single (e, f) (fun v hv hne ↦ ?_) (by simp)).trans ?_
    · by_contra hn
      exact (hlt v hn hne).ne (congrArg w (Finset.mem_antidiagonal.mp hv))
    · simp [hp.1, hq.1]
  · intro d hd hne
    have hn := MvPolynomial.mem_support_iff.mp hd
    rw [MvPolynomial.coeff_mul] at hn
    obtain ⟨v, hv, hvn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    have hsum := Finset.mem_antidiagonal.mp hv
    exact hsum ▸ hlt v hvn (fun hv' ↦ hne (hsum.symm.trans (congrArg (fun v ↦ v.1 + v.2) hv')))

/-- Highest monic exponents add under finite products. -/
theorem HasMonicLeadingTerm.prod (w : (σ →₀ ℕ) →+ ℕ) (s : Finset ι) (p : ι → MvPolynomial σ R)
    (e : ι → σ →₀ ℕ) (h : ∀ i ∈ s, HasMonicLeadingTerm w (p i) (e i)) :
    HasMonicLeadingTerm w (∏ i ∈ s, p i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasMonicLeadingTerm.one (R := R) w
  | @insert i t hit ih =>
      rw [Finset.prod_insert hit, Finset.sum_insert hit]
      exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

variable {K : Type*} [CommRing K]

/-- Distinct highest monic terms imply linear independence over the
coefficient ring. Terms tied in weight have independent coefficients. -/
theorem linearIndependent_of_monicLeadingTerms (w : (σ →₀ ℕ) →+ ℕ) (p : ι → MvPolynomial σ K)
    (e : ι → σ →₀ ℕ) (he : Function.Injective e) (hp : ∀ i, HasMonicLeadingTerm w (p i) (e i)) :
    LinearIndependent K p := by
  classical
  rw [linearIndependent_iff]
  intro l h
  by_contra hl
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image l.support (fun j ↦ w (e j))
    (Finsupp.support_nonempty_iff.mpr hl)
  have hcoeff := congrArg (fun q : MvPolynomial σ K ↦ q.coeff (e i)) h
  change (l.sum fun j c ↦ c • p j).coeff (e i) = 0 at hcoeff
  rw [Finsupp.sum, MvPolynomial.coeff_sum] at hcoeff
  have hsingle : (∑ j ∈ l.support, (l j • p j).coeff (e i)) = l i := by
    refine (Finset.sum_eq_single i (fun j hj hjne ↦ ?_) (fun hni ↦ (hni hi).elim)).trans ?_
    · have hz : (p j).coeff (e i) = 0 := by
        by_contra hn
        exact (hmax j hj).not_gt ((hp j).2 _ (MvPolynomial.mem_support_iff.mpr hn)
          (fun heq ↦ hjne (he heq).symm))
      simp [hz]
    · simp [(hp i).1]
  exact Finsupp.mem_support_iff.mp hi (hsingle ▸ hcoeff)

end QtSelection.LR.Horn
