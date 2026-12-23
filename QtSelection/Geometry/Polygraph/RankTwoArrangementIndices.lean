import QtSelection.Geometry.Polygraph.RankTwoOriginSpan
import QtSelection.Geometry.Polygraph.RankTwoArrangementNonvanishing

/-!
# Comparing exponent indices for the rank-two common basis
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph.RankTwo

open Finsupp

/-- The horizontal exponent vector associated to a pair of exponents. -/
def rankTwoExponent (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (exponentPair a b)

@[simp] theorem rankTwoExponent_apply (a b : ℕ) (i : Fin 2) :
    rankTwoExponent a b i = exponentPair a b i :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (exponentPair a b)) i

@[simp] theorem rankTwoExponent_eta (e : Fin 2 →₀ ℕ) : rankTwoExponent (e 0) (e 1) = e := by
  ext i
  fin_cases i <;> simp

theorem finsupp_degree_fin_two (e : Fin 2 →₀ ℕ) : e.degree = e 0 + e 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

@[simp] theorem rankTwoExponent_degree (a b : ℕ) : (rankTwoExponent a b).degree = a + b := by
  rw [finsupp_degree_fin_two]
  simp

theorem rankTwoExponent_support (a b : ℕ) :
    (rankTwoExponent a b).support = Finset.univ.filter fun i ↦ 0 < exponentPair a b i := by
  ext i
  simp [Finsupp.mem_support_iff, Nat.pos_iff_ne_zero]

/-- The indices selected by the bound in Haiman's equation (98). -/
def arrangementSelected (l m r k : ℕ) : Set (BasisIndex l) :=
  {t | (labelPrefix 2 r \ usedLabels (exponentPair t.2.1 t.2.2) t.1 k).card < m}

theorem arrangementSelected_iff_exponentSupport {l m r k : ℕ} (t : BasisIndex l) :
    t ∈ arrangementSelected l m r k ↔
      (labelPrefix 2 r \ ((rankTwoExponent t.2.1 t.2.2).support ∪ (labelPrefix l k).image t.1)).card < m := by
  change (labelPrefix 2 r \ usedLabels _ _ _).card < m ↔ _
  rw [usedLabels, prefixImage, rankTwoExponent_support]

/-- The selected indices of horizontal degree `d`. -/
abbrev SelectedBasisDegreeIndex (l m r k d : ℕ) :=
  {t : BasisIndex l // t.2.1 + t.2.2 = d ∧ t ∈ arrangementSelected l m r k}

/-- The matching section and monomial indices for the arrangement kernel in degree `d`. -/
abbrev SelectedSectionDegreeIndex (l m r k d : ℕ) :=
  {t : (Fin l → Fin 2) × {e : Fin 2 →₀ ℕ // e.degree = d} //
    (labelPrefix 2 r \ (t.2.val.support ∪ (labelPrefix l k).image t.1)).card < m}

/-- The indexed polynomials satisfying (98) have the same degree count as the
monomials killed on all permitted coordinate subspaces. -/
def selectedBasisDegreeIndexEquiv (l m r k d : ℕ) :
    SelectedBasisDegreeIndex l m r k d ≃ SelectedSectionDegreeIndex l m r k d where
  toFun t := ⟨(t.val.1, ⟨rankTwoExponent t.val.2.1 t.val.2.2, (rankTwoExponent_degree _ _).trans t.property.1⟩),
    (arrangementSelected_iff_exponentSupport t.val).mp t.property.2⟩
  invFun t := by
    let e := t.val.2.val
    refine ⟨(t.val.1, e 0, e 1), (finsupp_degree_fin_two e).symm.trans t.val.2.property, ?_⟩
    apply (arrangementSelected_iff_exponentSupport _).mpr
    simpa only [rankTwoExponent_eta] using t.property
  left_inv t := by
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext (by simp) (by simp))
  right_inv t := by
    apply Subtype.ext
    exact Prod.ext rfl (Subtype.ext (rankTwoExponent_eta _))

end QtSelection.Geometry.Polygraph.RankTwo
