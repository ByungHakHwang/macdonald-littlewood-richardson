import QtSelection.Geometry.MonomialChart
import Mathlib.RingTheory.MvPolynomial.Groebner

/-!
# Standard monomial bases of polynomial quotients

Over a field, the monomials outside the leading exponents of an ideal give
a basis of the quotient. Spanning follows from division by the family of
all nonzero members of the ideal, and independence follows by taking the
leading exponent of a polynomial supported on standard monomials.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart

open MvPolynomial

variable {σ K : Type*} [Field K]
variable (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ K))

/-- A standard exponent occurs as the degree of no nonzero polynomial in the ideal. -/
def IsStandard (a : σ →₀ ℕ) : Prop :=
  ∀ f : MvPolynomial σ K, f ∈ I → f ≠ 0 → m.degree f ≠ a

/-- Exponents of the standard monomials. -/
abbrev Standard := {a : σ →₀ ℕ // IsStandard m I a}

theorem isStandard_downward {a b : σ →₀ ℕ} (hab : a ≤ b) (hb : IsStandard m I b) :
    IsStandard m I a := by
  classical
  intro f hI hf hdeg
  let g : MvPolynomial σ K := monomial (b - a) 1
  have hg : g ≠ 0 := by simp [g]
  apply hb (g * f) (I.mul_mem_left g hI) (mul_ne_zero hg hf)
  rw [MonomialOrder.degree_mul hg hf, hdeg]
  have h : m.degree g = b - a := by
    change m.degree (monomial (b - a) (1 : K)) = b - a
    rw [MonomialOrder.degree_monomial]
    simp
  rw [h, tsub_add_cancel_of_le hab]

/-- The class of a standard monomial in the quotient. -/
def standardMonomial (a : Standard m I) : MvPolynomial σ K ⧸ I :=
  Ideal.Quotient.mk I (monomial a.val 1)

private def extendCoefficients :
    (Standard m I →₀ K) →ₗ[K] MvPolynomial σ K :=
  (AddMonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ Finsupp.lmapDomain K K Subtype.val

private theorem extendCoefficients_coeff (l : Standard m I →₀ K) :
    (extendCoefficients m I l).coeff = Finsupp.embDomain ⟨Subtype.val, Subtype.val_injective⟩ l := by
  change Finsupp.mapDomain Subtype.val l = _
  exact (Finsupp.embDomain_eq_mapDomain
    (⟨Subtype.val, Subtype.val_injective⟩ : Standard m I ↪ (σ →₀ ℕ)) l).symm

private theorem extendCoefficients_mem_support {l : Standard m I →₀ K} {a : σ →₀ ℕ}
    (ha : a ∈ (extendCoefficients m I l).support) : IsStandard m I a := by
  change a ∈ (extendCoefficients m I l).coeff.support at ha
  rw [extendCoefficients_coeff, Finsupp.support_embDomain, Finset.mem_map] at ha
  rcases ha with ⟨b, _, rfl⟩
  exact b.prop

theorem standardMonomial_linearIndependent : LinearIndependent K (standardMonomial m I) := by
  rw [linearIndependent_iff]
  intro l hl
  let π := Ideal.Quotient.mkₐ K I
  have hcomb : Finsupp.linearCombination K (standardMonomial m I) =
      π.toLinearMap.comp (extendCoefficients m I) := by
    apply Finsupp.lhom_ext
    intro a c
    rw [Finsupp.linearCombination_single, LinearMap.comp_apply]
    change c • π (monomial a.val 1) =
      π (AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain Subtype.val (Finsupp.single a c)))
    rw [Finsupp.mapDomain_single, AddMonoidAlgebra.ofCoeff_single, single_eq_monomial]
    have h : c • monomial a.val (1 : K) = monomial a.val c := by simp [smul_monomial]
    rw [← h, map_smul]
  rw [hcomb] at hl
  change Ideal.Quotient.mk I (extendCoefficients m I l) = 0 at hl
  have hI := Ideal.Quotient.eq_zero_iff_mem.mp hl
  have hz : extendCoefficients m I l = 0 := by
    by_contra hp
    have hs := extendCoefficients_mem_support m I (MonomialOrder.degree_mem_support (m := m) hp)
    exact hs _ hI hp rfl
  have hc := congrArg AddMonoidAlgebra.coeff hz
  rw [extendCoefficients_coeff, AddMonoidAlgebra.coeff_zero] at hc
  exact Finsupp.embDomain_eq_zero.mp hc

theorem standardMonomial_span : ⊤ ≤ Submodule.span K (Set.range (standardMonomial m I)) := by
  classical
  intro p _
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective p
  let b : {g : MvPolynomial σ K // g ∈ I ∧ g ≠ 0} → MvPolynomial σ K := Subtype.val
  have hb (i : {g : MvPolynomial σ K // g ∈ I ∧ g ≠ 0}) :
      IsUnit (m.leadingCoeff (b i)) :=
    isUnit_iff_ne_zero.mpr (MonomialOrder.leadingCoeff_ne_zero_iff.mpr i.prop.2)
  obtain ⟨g, r, hfr, _, hr⟩ := m.div (b := b) hb f
  have hcomb : Finsupp.linearCombination (MvPolynomial σ K) b g ∈ I := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    apply I.sum_mem
    intro i _
    exact I.mul_mem_left (g i) i.prop.1
  have hq : Ideal.Quotient.mk I f = Ideal.Quotient.mk I r := by
    rw [hfr, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hcomb, zero_add]
  let π := Ideal.Quotient.mkₐ K I
  rw [hq, r.as_sum, map_sum]
  apply Submodule.sum_mem
  intro a ha
  have ha' : IsStandard m I a := by
    intro q hI hq he
    exact hr a ha ⟨q, hI, hq⟩ (by rw [show m.degree (b ⟨q, hI, hq⟩) = a from he])
  change π (monomial a (r.coeff a)) ∈ _
  have hc : monomial a (r.coeff a) = r.coeff a • monomial a 1 := by
    simp [smul_monomial]
  rw [hc, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, ha'⟩, rfl⟩)

/-- The standard monomials are a basis of the plane quotient over the field. -/
def standardBasis : Module.Basis (Standard m I) K (MvPolynomial σ K ⧸ I) :=
  Module.Basis.mk (standardMonomial_linearIndependent m I) (standardMonomial_span m I)

theorem standardBasis_apply (a : Standard m I) :
    standardBasis m I a = standardMonomial m I a :=
  Module.Basis.mk_apply _ _ _

end QtSelection.Geometry.MonomialChart
