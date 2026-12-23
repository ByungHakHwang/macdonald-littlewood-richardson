module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.Ring

/-!
# Macdonald hook ratios

The two entries of a hook give its arm and leg. Products of hook ratios are
indexed by finitely supported integer exponent tables.
-/

@[expose] public section

namespace QtSelection

open scoped Polynomial
open Polynomial (C X)

/-- The arm and leg of a hook. -/
abbrev Hook := ℕ × ℕ

/-- The polynomial ring with parameters `q` and `t`. -/
abbrev QTPolynomial := MvPolynomial (Fin 2) ℚ

/-- The fraction field of the two-parameter polynomial ring. -/
abbrev QTField := FractionRing QTPolynomial

noncomputable def qPolynomial : QTPolynomial := MvPolynomial.X 0

noncomputable def tPolynomial : QTPolynomial := MvPolynomial.X 1

noncomputable def qParameter : QTField := algebraMap QTPolynomial QTField qPolynomial

noncomputable def tParameter : QTField := algebraMap QTPolynomial QTField tPolynomial

theorem qParameter_ne_zero : qParameter ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective QTPolynomial QTField)).2
    (MvPolynomial.X_ne_zero 0)

theorem tParameter_ne_zero : tParameter ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective QTPolynomial QTField)).2
    (MvPolynomial.X_ne_zero 1)

/-- Total degree of the nonconstant monomial of either hook factor. -/
def hookDegree (hook : Hook) : ℕ := hook.1 + hook.2 + 1

noncomputable def lowerPolynomial (hook : Hook) : QTPolynomial :=
  1 - qPolynomial ^ hook.1 * tPolynomial ^ (hook.2 + 1)

noncomputable def upperPolynomial (hook : Hook) : QTPolynomial :=
  1 - qPolynomial ^ (hook.1 + 1) * tPolynomial ^ hook.2

noncomputable def hookLower (hook : Hook) : QTField :=
  algebraMap QTPolynomial QTField (lowerPolynomial hook)

noncomputable def hookUpper (hook : Hook) : QTField :=
  algebraMap QTPolynomial QTField (upperPolynomial hook)

theorem hookLower_eq (hook : Hook) :
    hookLower hook = 1 - qParameter ^ hook.1 * tParameter ^ (hook.2 + 1) := by
  simp only [hookLower, lowerPolynomial, map_sub, map_one, map_mul, map_pow,
    qParameter, tParameter]

theorem hookUpper_eq (hook : Hook) :
    hookUpper hook = 1 - qParameter ^ (hook.1 + 1) * tParameter ^ hook.2 := by
  simp only [hookUpper, upperPolynomial, map_sub, map_one, map_mul, map_pow,
    qParameter, tParameter]

/-- The ratio of the lower hook factor to the upper hook factor. -/
noncomputable def hookRatio (hook : Hook) : QTField :=
  hookLower hook / hookUpper hook

/-- The product of the hook ratios with the given integer exponents. -/
noncomputable def hookProduct (exponents : Hook →₀ ℤ) : QTField :=
  exponents.prod fun hook exponent ↦ hookRatio hook ^ exponent

-- In this map the outer variable tracks total degree and the inner one
-- tracks the exponent of `t`: send `q` to `X` and `t` to `C Y * X`.
private noncomputable def degreeMap : QTPolynomial →+* ℚ[X][X] :=
  MvPolynomial.eval₂Hom (C.comp C) fun i ↦ if i = 0 then X else C X * X

private theorem degreeMap_monomial (a l : ℕ) :
    degreeMap (qPolynomial ^ a * tPolynomial ^ l) = C ((X : ℚ[X]) ^ l) * X ^ (a + l) := by
  have hq : degreeMap qPolynomial = X := by
    simp [degreeMap, qPolynomial, MvPolynomial.eval₂Hom_X']
  have ht : degreeMap tPolynomial = C X * X := by
    simp [degreeMap, tPolynomial, MvPolynomial.eval₂Hom_X']
  rw [map_mul, map_pow, map_pow, hq, ht, mul_pow, ← map_pow, mul_left_comm, ← pow_add]

private theorem degreeMap_lower (hook : Hook) :
    degreeMap (lowerPolynomial hook) = 1 - C ((X : ℚ[X]) ^ (hook.2 + 1)) * X ^ hookDegree hook := by
  rw [lowerPolynomial, map_sub, map_one, degreeMap_monomial, hookDegree, Nat.add_assoc]

private theorem degreeMap_upper (hook : Hook) :
    degreeMap (upperPolynomial hook) = 1 - C ((X : ℚ[X]) ^ hook.2) * X ^ hookDegree hook := by
  rw [upperPolynomial, map_sub, map_one, degreeMap_monomial, hookDegree]
  congr 3
  omega

theorem lowerPolynomial_ne_zero (hook : Hook) : lowerPolynomial hook ≠ 0 := by
  have h : (degreeMap (lowerPolynomial hook)).coeff 0 = 1 := by
    simp [degreeMap_lower, hookDegree]
  intro hzero
  simp [hzero] at h

theorem upperPolynomial_ne_zero (hook : Hook) : upperPolynomial hook ≠ 0 := by
  have h : (degreeMap (upperPolynomial hook)).coeff 0 = 1 := by
    simp [degreeMap_upper, hookDegree]
  intro hzero
  simp [hzero] at h

theorem hookLower_ne_zero (hook : Hook) : hookLower hook ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective QTPolynomial QTField)).2
    (lowerPolynomial_ne_zero hook)

theorem hookUpper_ne_zero (hook : Hook) : hookUpper hook ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective QTPolynomial QTField)).2
    (upperPolynomial_ne_zero hook)

/-- Positive powers of the first generic parameter are distinct from one. -/
theorem one_sub_qParameter_pow_ne_zero (r : ℕ) : 1 - qParameter ^ (r + 1) ≠ 0 := by
  simpa [hookUpper_eq] using hookUpper_ne_zero (r, 0)

/-- Positive powers of the second generic parameter are distinct from one. -/
theorem one_sub_tParameter_pow_ne_zero (r : ℕ) : 1 - tParameter ^ (r + 1) ≠ 0 := by
  simpa [hookLower_eq] using hookLower_ne_zero (0, r)

theorem hookRatio_ne_zero (hook : Hook) : hookRatio hook ≠ 0 :=
  div_ne_zero (hookLower_ne_zero hook) (hookUpper_ne_zero hook)

theorem hookProduct_ne_zero (exponents : Hook →₀ ℤ) : hookProduct exponents ≠ 0 :=
  Finsupp.prod_ne_zero_iff.2 fun hook _ ↦ zpow_ne_zero _ (hookRatio_ne_zero hook)

-- This representation keeps exactly the constant and first possible nonconstant
-- coefficients. Multiplication adds the latter because the degree is positive.
private def FirstTerm (degree : ℕ) (lead : ℚ[X]) (p : ℚ[X][X]) : Prop :=
  ∃ tail : ℚ[X][X], p = 1 + X ^ degree * (C lead + X * tail)

private theorem firstTerm_one (degree : ℕ) : FirstTerm degree 0 1 :=
  ⟨0, by simp⟩

private theorem FirstTerm.coeff_eq {degree : ℕ} {lead : ℚ[X]} {p : ℚ[X][X]}
    (hdegree : 0 < degree) (hp : FirstTerm degree lead p) : p.coeff degree = lead := by
  obtain ⟨tail, rfl⟩ := hp
  simp [Polynomial.coeff_one, hdegree.ne', Polynomial.coeff_X_pow_mul']

private theorem FirstTerm.mul {degree : ℕ} {left right : ℚ[X]} {p q : ℚ[X][X]}
    (hdegree : 0 < degree) (hp : FirstTerm degree left p) (hq : FirstTerm degree right q) :
    FirstTerm degree (left + right) (p * q) := by
  obtain ⟨leftTail, rfl⟩ := hp
  obtain ⟨rightTail, rfl⟩ := hq
  refine ⟨leftTail + rightTail +
    X ^ (degree - 1) * (C left + X * leftTail) * (C right + X * rightTail), ?_⟩
  have hsplit : (X : ℚ[X][X]) ^ degree = X ^ (degree - 1) * X := by
    nth_rewrite 1 [show degree = degree - 1 + 1 by omega]
    rw [pow_succ]
  rw [map_add, hsplit]
  ring

private theorem FirstTerm.pow {degree : ℕ} {lead : ℚ[X]} {p : ℚ[X][X]}
    (hdegree : 0 < degree) (hp : FirstTerm degree lead p) (n : ℕ) :
    FirstTerm degree ((n : ℚ[X]) * lead) (p ^ n) := by
  induction n with
  | zero => simpa using firstTerm_one degree
  | succ n ih =>
    simpa [pow_succ, Nat.cast_succ, add_mul] using ih.mul hdegree hp

private theorem firstTerm_prod {ι : Type*} {degree : ℕ} (hdegree : 0 < degree)
    (s : Finset ι) (lead : ι → ℚ[X]) (p : ι → ℚ[X][X])
    (hp : ∀ i ∈ s, FirstTerm degree (lead i) (p i)) :
    FirstTerm degree (∑ i ∈ s, lead i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using firstTerm_one degree
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (hp i (Finset.mem_insert_self ..)).mul hdegree
      (ih fun j hj ↦ hp j (Finset.mem_insert_of_mem hj))

private theorem firstTerm_one_sub_monomial {degree exponent : ℕ} (hle : degree ≤ exponent)
    (v : ℚ[X]) :
    FirstTerm degree (if exponent = degree then -v else 0) (1 - C v * X ^ exponent) := by
  by_cases heq : exponent = degree
  · subst exponent
    refine ⟨0, ?_⟩
    simp
    ring
  · refine ⟨-C v * X ^ (exponent - degree - 1), ?_⟩
    have hexponent : exponent = degree + 1 + (exponent - degree - 1) := by omega
    rw [ite_eq_right heq, map_zero, zero_add]
    nth_rewrite 1 [hexponent]
    rw [pow_add, pow_succ]
    ring

-- Clear denominators by separating each exponent into its positive and
-- negative parts. The two products use the same support.
private theorem clearHookDenominators (table : Hook →₀ ℤ) (h : hookProduct table = 1) :
    (∏ k ∈ table.support, lowerPolynomial k ^ (table k).toNat *
      upperPolynomial k ^ (-table k).toNat) =
    (∏ k ∈ table.support, lowerPolynomial k ^ (-table k).toNat *
      upperPolynomial k ^ (table k).toNat) := by
  have hterm (k : Hook) (m : ℤ) :
      hookRatio k ^ m =
        (hookLower k ^ m.toNat * hookUpper k ^ (-m).toNat) /
        (hookLower k ^ (-m).toNat * hookUpper k ^ m.toNat) := by
    nth_rewrite 1 [← Int.toNat_sub_toNat_neg m]
    rw [zpow_sub₀ (hookRatio_ne_zero k), zpow_natCast, zpow_natCast, hookRatio,
      div_pow, div_pow]
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  simp only [hookProduct, Finsupp.prod, hterm, Finset.prod_div_distrib] at h
  have hdenom :
      (∏ k ∈ table.support, hookLower k ^ (-table k).toNat *
        hookUpper k ^ (table k).toNat) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ ↦
      mul_ne_zero (pow_ne_zero _ (hookLower_ne_zero k)) (pow_ne_zero _ (hookUpper_ne_zero k))
  apply IsFractionRing.injective QTPolynomial QTField
  simpa only [map_prod, map_mul, map_pow, hookLower, hookUpper] using
    (div_eq_one_iff_eq hdenom).1 h

/-- A product of hook ratios is `1` only for the zero exponent table. -/
theorem hookProduct_eq_one_imp_eq_zero (table : Hook →₀ ℤ) (h : hookProduct table = 1) :
    table = 0 := by
  classical
  by_contra htable
  have hsupport : table.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 (fun heq ↦ htable (Finsupp.support_eq_empty.1 heq))
  obtain ⟨least, hleast, hmin⟩ := Finset.exists_min_image table.support hookDegree hsupport
  let degree := hookDegree least
  have hdegree : 0 < degree := by simp [degree, hookDegree]
  let lowerLead (k : Hook) : ℚ[X] :=
    if hookDegree k = degree then -X ^ (k.2 + 1) else 0
  let upperLead (k : Hook) : ℚ[X] :=
    if hookDegree k = degree then -X ^ k.2 else 0
  have hside (left right : Hook → ℕ) :
      FirstTerm degree
        (∑ k ∈ table.support,
          ((left k : ℚ[X]) * lowerLead k + (right k : ℚ[X]) * upperLead k))
        (degreeMap
          (∏ k ∈ table.support, lowerPolynomial k ^ left k * upperPolynomial k ^ right k)) := by
    rw [map_prod]
    apply firstTerm_prod hdegree
    intro k hk
    rw [map_mul, map_pow, map_pow, degreeMap_lower, degreeMap_upper]
    exact
      ((firstTerm_one_sub_monomial (hmin k hk) (X ^ (k.2 + 1))).pow hdegree (left k)).mul hdegree
        ((firstTerm_one_sub_monomial (hmin k hk) (X ^ k.2)).pow hdegree (right k))
  have hleft := (hside (fun k ↦ (table k).toNat) (fun k ↦ (-table k).toNat)).coeff_eq hdegree
  have hright := (hside (fun k ↦ (-table k).toNat) (fun k ↦ (table k).toNat)).coeff_eq hdegree
  have hequal : _ = _ := hleft.symm.trans
    ((congrArg (fun p : QTPolynomial ↦ (degreeMap p).coeff degree)
      (clearHookDenominators table h)).trans hright)
  have hsum :
      (∑ k ∈ table.support,
        (table k : ℚ[X]) * (if hookDegree k = degree then X ^ k.2 else 0)) = 0 := by
    have hsum_mul :
        (1 - X : ℚ[X]) * (∑ k ∈ table.support,
          (table k : ℚ[X]) * (if hookDegree k = degree then X ^ k.2 else 0)) = 0 := by
      apply Eq.trans _ (sub_eq_zero.2 hequal)
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      have hcast : ((table k).toNat : ℚ[X]) - ((-table k).toNat : ℚ[X]) = table k := by
        exact_mod_cast Int.toNat_sub_toNat_neg (table k)
      by_cases hk : hookDegree k = degree
      · simp only [lowerLead, upperLead, hk, ite_true, pow_succ]
        rw [← hcast]
        ring
      · simp [lowerLead, upperLead, hk]
    have hne : (1 - X : ℚ[X]) ≠ 0 :=
      sub_ne_zero.mpr (by simpa only [map_one] using (Polynomial.X_ne_C (1 : ℚ)).symm)
    exact (mul_eq_zero.mp hsum_mul).resolve_left hne
  have hcoeff := congrArg (fun p : ℚ[X] ↦ p.coeff least.2) hsum
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single least] at hcoeff
  · have hzero : (table least : ℚ) = 0 := by
      simpa [degree] using hcoeff
    exact (Finsupp.mem_support_iff.1 hleast) (by exact_mod_cast hzero)
  · intro k _ hk
    by_cases hsame : hookDegree k = degree
    · have hleg : least.2 ≠ k.2 := by
        intro hleg
        apply hk
        apply Prod.ext
        · dsimp [degree, hookDegree] at hsame
          omega
        · exact hleg.symm
      simp [hsame, Polynomial.coeff_X_pow, hleg]
    · simp [hsame]
  · exact fun hnot ↦ (hnot hleast).elim

@[simp] theorem hookProduct_zero : hookProduct 0 = 1 := by
  simp [hookProduct]

@[simp] theorem hookProduct_single (hook : Hook) (exponent : ℤ) :
    hookProduct (Finsupp.single hook exponent) = hookRatio hook ^ exponent := by
  simp [hookProduct, Finsupp.prod_single_index]

theorem hookProduct_eq_one_iff (table : Hook →₀ ℤ) :
    hookProduct table = 1 ↔ table = 0 :=
  ⟨hookProduct_eq_one_imp_eq_zero table, fun h ↦ h ▸ hookProduct_zero⟩

theorem hookProduct_add (left right : Hook →₀ ℤ) :
    hookProduct (left + right) = hookProduct left * hookProduct right :=
  Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) fun hook a b ↦
    zpow_add₀ (hookRatio_ne_zero hook) a b

theorem hookProduct_finset_sum {α : Type*} (indices : Finset α) (f : α → Hook →₀ ℤ) :
    hookProduct (∑ a ∈ indices, f a) = ∏ a ∈ indices, hookProduct (f a) :=
  (Finsupp.prod_finsetSum_index (fun _ ↦ zpow_zero _) fun hook a b ↦
    zpow_add₀ (hookRatio_ne_zero hook) a b).symm

theorem hookProduct_sub (left right : Hook →₀ ℤ) :
    hookProduct (left - right) = hookProduct left / hookProduct right := by
  apply (eq_div_iff_mul_eq (hookProduct_ne_zero right)).2
  rw [← hookProduct_add, sub_add_cancel]

theorem hookProduct_injective : Function.Injective hookProduct := by
  intro left right h
  apply sub_eq_zero.mp
  apply hookProduct_eq_one_imp_eq_zero
  rw [hookProduct_sub, h, div_self (hookProduct_ne_zero right)]

end QtSelection
