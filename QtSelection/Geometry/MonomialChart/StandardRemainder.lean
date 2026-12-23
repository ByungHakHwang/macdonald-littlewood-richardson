import QtSelection.Geometry.MonomialChart.StandardBasis

/-!
# Degree control for standard representatives

The field quotient basis can be computed by division without increasing the
leading exponent. This is the triangularity required for a monomial
degeneration of the plane family.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart

open MvPolynomial

variable {σ K : Type*} [Field K]
variable (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ K))

/-- A quotient class has a representative supported on standard monomials
of order at most the degree of the original representative. -/
theorem exists_standardRemainder (f : MvPolynomial σ K) :
    ∃ r : MvPolynomial σ K, Ideal.Quotient.mk I f = Ideal.Quotient.mk I r ∧
      ∀ c ∈ r.support, IsStandard m I c ∧ m.toSyn c ≤ m.toSyn (m.degree f) := by
  let b : {g : MvPolynomial σ K // g ∈ I ∧ g ≠ 0} → MvPolynomial σ K := Subtype.val
  have hb (i : {g : MvPolynomial σ K // g ∈ I ∧ g ≠ 0}) : IsUnit (m.leadingCoeff (b i)) :=
    isUnit_iff_ne_zero.mpr (MonomialOrder.leadingCoeff_ne_zero_iff.mpr i.property.2)
  obtain ⟨g, r, hfr, hDegree, hStandard⟩ := m.div (b := b) hb f
  let p := Finsupp.linearCombination (MvPolynomial σ K) b g
  have hp : p ∈ I := by
    dsimp only [p]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact I.sum_mem fun i _ ↦ I.mul_mem_left (g i) i.property.1
  have hpd : m.toSyn (m.degree p) ≤ m.toSyn (m.degree f) := by
    dsimp only [p]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine MonomialOrder.degree_sum_le.trans (Finset.sup_le ?_)
    intro i _
    simpa only [smul_eq_mul, mul_comm] using hDegree i
  have hr : r = f - p := by rw [hfr, add_sub_cancel_left]
  have hrd : m.toSyn (m.degree r) ≤ m.toSyn (m.degree f) := by
    rw [hr]
    exact MonomialOrder.degree_sub_le.trans (sup_le le_rfl hpd)
  refine ⟨r, ?_, fun c hc ↦ ⟨?_, (MonomialOrder.le_degree_of_mem_support hc).trans hrd⟩⟩
  · rw [hfr, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hp, zero_add]
  · intro q hq hqn he
    exact hStandard c hc ⟨q, hq, hqn⟩ (le_of_eq he)

/-- Standard representatives supply the coefficients of the standard-monomial basis. -/
theorem standardBasis_repr_mk (r : MvPolynomial σ K)
    (h : ∀ a ∈ r.support, IsStandard m I a) (c : Standard m I) :
    (standardBasis m I).repr (Ideal.Quotient.mk I r) c = r.coeff c.val := by
  classical
  let B := standardBasis m I
  calc
    _ = ∑ a ∈ r.support.attach,
        B.repr (Ideal.Quotient.mk I (monomial a.val (r.coeff a.val))) c := by
      calc
        _ = ∑ a ∈ r.support,
            B.repr (Ideal.Quotient.mk I (monomial a (r.coeff a))) c := by
          conv_lhs => rw [r.as_sum, map_sum, map_sum, Finsupp.finsetSum_apply]
        _ = _ := (Finset.sum_attach r.support
          (fun a ↦ B.repr (Ideal.Quotient.mk I (monomial a (r.coeff a))) c)).symm
    _ = ∑ a ∈ r.support.attach, if a.val = c.val then r.coeff a.val else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      let j : Standard m I := ⟨a.val, h a.val a.property⟩
      have hm : monomial a.val (r.coeff a.val) = r.coeff a.val • monomial a.val 1 := by
        simp [smul_monomial]
      let f := Ideal.Quotient.mkₐ K I
      change B.repr (f (monomial a.val (r.coeff a.val))) c = _
      rw [hm, map_smul]
      have hj : B j = f (monomial a.val 1) := standardBasis_apply m I j
      rw [← hj, map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply]
      by_cases ha : a.val = c.val
      · have he : j = c := Subtype.ext ha
        simp [ha, he]
      · have he : c ≠ j := fun he ↦ ha (congrArg Subtype.val he.symm)
        simp [ha, Ne.symm he]
    _ = _ := by
      rw [Finset.sum_attach r.support (fun a ↦ if a = c.val then r.coeff a else 0),
        Finset.sum_eq_single c.val]
      · simp
      · intro a _ ha
        simp [ha]
      · intro ha
        simp [notMem_support_iff.mp ha]

/-- The multiplication table of a standard basis is triangular in its monomial order. -/
theorem standardBasis_repr_monomial_eq_zero_of_lt (a : σ →₀ ℕ) (c : Standard m I)
    (h : m.toSyn a < m.toSyn c.val) :
    (standardBasis m I).repr (Ideal.Quotient.mk I (monomial a 1)) c = 0 := by
  classical
  obtain ⟨r, hq, hs⟩ := exists_standardRemainder m I (monomial a 1)
  rw [hq, standardBasis_repr_mk m I r (fun b hb ↦ (hs b hb).1)]
  apply notMem_support_iff.mp
  intro hc
  have he : m.degree (monomial a (1 : K)) = a := by
    rw [MonomialOrder.degree_monomial]
    simp
  exact (not_le_of_gt h) (by simpa only [he] using (hs c.val hc).2)

end QtSelection.Geometry.MonomialChart
