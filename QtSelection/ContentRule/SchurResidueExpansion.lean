import QtSelection.Diagram
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.HahnSeries.Summable

/-!
# Constant terms of products of alternants

We work in the field of iterated Laurent series in `t_1, …, t_d`, where every quotient of products
of differences `t_i - t_j` has one expansion. If such a quotient has at most `d - 2` more factors in
the denominator than in the numerator, then the constant term of its product with a monomial
vanishes when all proper partial sums of the exponents are large. Hence bounded shifts of the
exponents do not change the constant terms when the excess is `d - 1`.

The exponents of an alternant are divided into groups of consecutive integers. We sum products of
three alternants over the changes of two entries in given groups, and write the result as a sum over
the assignments of the variables to the exponents, where each group gives a Vandermonde factor.
-/

noncomputable section

namespace QtSelection.ContentRule

open Finset Equiv

variable {d : ℕ}

/-- The vector with the value `a` at the index `p` of the list `h` and zero elsewhere. -/
def entryVector (h : Role) (p : Fin d) (a : ℤ) : Role → Fin d → ℤ := Pi.single h (Pi.single p a)

theorem entryVector_apply (h h' : Role) (p p' : Fin d) (a : ℤ) :
    entryVector h p a h' p' = if h' = h ∧ p' = p then a else 0 := by
  unfold entryVector
  by_cases h1 : h' = h
  · subst h1; simp [Pi.single_apply]
  · simp [h1]

namespace SchurResidue

section Expansion

/-- Iterated Laurent series in `t_1, …, t_d`, expanded in the monomials `t_i / t_j` with
`i < j`. They form a field that contains the Laurent polynomials. -/
abbrev Series (d : ℕ) := HahnSeries (Lex (Fin d → ℤ)) ℚ

/-- The monomial with the exponent vector `w`. -/
def mon (w : Fin d → ℤ) : Series d := HahnSeries.single (toLex w) 1

/-- The difference of the two variables of a pair. -/
def varDiff (e : Fin d × Fin d) : Series d := mon (Pi.single e.1 1) - mon (Pi.single e.2 1)

/-- The product of the differences over a family of pairs. -/
def prodDiff (E : Multiset (Fin d × Fin d)) : Series d := (E.map varDiff).prod

theorem mon_add (v w : Fin d → ℤ) : mon (v + w) = mon v * mon w := by
  rw [mon, mon, mon, HahnSeries.single_mul_single, mul_one]; rfl

theorem mon_zero : mon (0 : Fin d → ℤ) = 1 := rfl

theorem coeff_mon_mul (w : Fin d → ℤ) (x : Series d) (a : Lex (Fin d → ℤ)) :
    (mon w * x).coeff a = x.coeff (a - toLex w) := by
  rw [mon, HahnSeries.coeff_single_mul, one_mul]

theorem coeff_mon (w : Fin d → ℤ) (a : Lex (Fin d → ℤ)) :
    (mon w).coeff a = if a = toLex w then 1 else 0 := by
  rw [mon, HahnSeries.coeff_single]; congr

theorem varDiff_ne_zero {e : Fin d × Fin d} (h : e.1 ≠ e.2) : varDiff e ≠ 0 := by
  intro h0
  have := congrArg (fun x : Series d ↦ x.coeff (toLex (Pi.single e.1 1))) h0
  have hne : (toLex (Pi.single e.1 1) : Lex (Fin d → ℤ)) ≠ toLex (Pi.single e.2 1) := fun hs ↦ by
    simpa [h] using congrFun (congrArg ofLex hs) e.1
  simp [varDiff, coeff_mon, hne] at this

/-- The degree in the variables of `B`. -/
private def deg (B : Finset (Fin d)) (w : Lex (Fin d → ℤ)) : ℤ := ∑ i ∈ B, ofLex w i

private theorem deg_add (B : Finset (Fin d)) (v w : Lex (Fin d → ℤ)) :
    deg B (v + w) = deg B v + deg B w := sum_add_distrib

/-- All exponents of `x` have degree in `S` in the variables of `B`. -/
private def DegIn (B : Finset (Fin d)) (S : Set ℤ) (x : Series d) : Prop :=
  ∀ w, x.coeff w ≠ 0 → deg B w ∈ S

private theorem DegIn.mul {B : Finset (Fin d)} {S S' T : Set ℤ} {x y : Series d} (hx : DegIn B S x)
    (hy : DegIn B S' y) (hT : ∀ a ∈ S, ∀ b ∈ S', a + b ∈ T) : DegIn B T (x * y) := by
  intro w hw
  rw [HahnSeries.coeff_mul] at hw
  obtain ⟨p, hp, h⟩ := exists_ne_zero_of_sum_ne_zero hw
  rw [Finset.mem_antidiagonal] at hp
  rw [← hp.2.2, deg_add]
  exact hT _ (hx _ (left_ne_zero_of_mul h)) _ (hy _ (right_ne_zero_of_mul h))

private theorem DegIn.inv {B : Finset (Fin d)} {k : ℤ} {x : Series d} (hx : DegIn B {k} x)
    (h0 : x ≠ 0) : DegIn B {-k} x⁻¹ := by
  let y : Series d := ⟨fun w ↦ if deg B w = -k then x⁻¹.coeff w else 0,
    x⁻¹.isPWO_support.mono fun w hw ↦ by
      by_contra h
      simp only [HahnSeries.mem_support, not_not] at h
      simp [h] at hw⟩
  have hy (w) : y.coeff w = if deg B w = -k then x⁻¹.coeff w else 0 := rfl
  have hsub : y.support ⊆ x⁻¹.support := fun w hw h ↦ hw (by simp [hy, h])
  have h1 : x * y = 1 := by
    ext w
    have hinv := congrArg (fun z : Series d ↦ z.coeff w) (mul_inv_cancel₀ h0)
    simp only [HahnSeries.coeff_mul] at hinv
    rw [HahnSeries.coeff_mul_right' x⁻¹.isPWO_support hsub]
    have hterm : ∀ p ∈ antidiagonal x.isPWO_support x⁻¹.isPWO_support w,
        x.coeff p.1 * y.coeff p.2 =
          if deg B w = 0 then x.coeff p.1 * x⁻¹.coeff p.2 else 0 := by
      intro p hp
      rw [Finset.mem_antidiagonal] at hp
      have h1 : deg B p.1 = k := hx _ hp.1
      have : deg B p.2 = -k ↔ deg B w = 0 := by rw [← hp.2.2, deg_add, h1]; omega
      simp only [hy, this]
      split_ifs <;> simp
    rw [sum_congr rfl hterm]
    split_ifs with h
    · exact hinv
    · rw [sum_const_zero, HahnSeries.coeff_one, ite_eq_right]
      rintro rfl
      exact h sum_const_zero
  rw [← eq_inv_of_mul_eq_one_right h1]
  intro w hw
  by_contra h
  exact hw ((hy w).trans (ite_eq_right h))

private theorem deg_zero (B : Finset (Fin d)) : deg B 0 = 0 := sum_const_zero

private theorem deg_single (B : Finset (Fin d)) (i : Fin d) :
    deg B (toLex (Pi.single i 1)) = if i ∈ B then 1 else 0 := by
  simp [deg, Pi.single_apply]

private theorem DegIn.varDiff {B : Finset (Fin d)} {S : Set ℤ} {e : Fin d × Fin d}
    (h1 : (if e.1 ∈ B then 1 else 0) ∈ S) (h2 : (if e.2 ∈ B then 1 else 0) ∈ S) :
    DegIn B S (varDiff e) := by
  intro w hw
  rw [SchurResidue.varDiff, HahnSeries.coeff_sub, coeff_mon, coeff_mon] at hw
  by_cases hw1 : w = toLex (Pi.single e.1 1)
  · rwa [hw1, deg_single]
  by_cases hw2 : w = toLex (Pi.single e.2 1)
  · rwa [hw2, deg_single]
  · simp [hw1, hw2] at hw

private theorem degIn_one (B : Finset (Fin d)) : DegIn B {k | |k| ≤ 0} (1 : Series d) := by
  intro w hw
  rw [HahnSeries.coeff_one] at hw
  have : w = 0 := by_contra fun h ↦ hw (by simp [h])
  simp [this, deg_zero]

private theorem abs_add_le' {m n a b : ℤ} (ha : |a| ≤ m) (hb : |b| ≤ n) : |a + b| ≤ m + n :=
  (abs_add_le _ _).trans (add_le_add ha hb)

private theorem degIn_prodDiff (B : Finset (Fin d)) (E : Multiset (Fin d × Fin d)) :
    DegIn B {k | |k| ≤ E.card} (prodDiff E) := by
  induction E using Multiset.induction_on with
  | empty => simpa [prodDiff] using degIn_one B
  | cons e E ih =>
    rw [prodDiff, Multiset.map_cons, Multiset.prod_cons]
    refine (DegIn.varDiff (S := {k | |k| ≤ 1}) ?_ ?_).mul ih fun a ha b hb ↦ ?_
    · split_ifs <;> simp
    · split_ifs <;> simp
    · have := abs_add_le' (Set.mem_ofPred.mp ha) (Set.mem_ofPred.mp hb)
      simp only [Multiset.card_cons, Set.mem_ofPred, Nat.cast_add, Nat.cast_one]
      omega

private theorem degIn_prodDiff_inv {B : Finset (Fin d)} {E : Multiset (Fin d × Fin d)}
    (hne : ∀ e ∈ E, e.1 ≠ e.2) (hB : ∀ e ∈ E, e.1 ∈ B ↔ e.2 ∈ B) :
    DegIn B {k | |k| ≤ E.card} (prodDiff E)⁻¹ := by
  induction E using Multiset.induction_on with
  | empty => simpa [prodDiff] using degIn_one B
  | cons e E ih =>
    rw [prodDiff, Multiset.map_cons, Multiset.prod_cons, mul_inv]
    have he := hB e (Multiset.mem_cons_self e E)
    refine ((DegIn.varDiff (S := {if e.1 ∈ B then 1 else 0}) rfl (by simp [he])).inv
      (varDiff_ne_zero (hne e (Multiset.mem_cons_self e E)))).mul
      (ih (fun a ha ↦ hne a (Multiset.mem_cons_of_mem ha))
        fun a ha ↦ hB a (Multiset.mem_cons_of_mem ha)) fun a ha b hb ↦ ?_
    have h1 : |a| ≤ 1 := by
      rw [Set.mem_singleton_iff.mp ha]; split_ifs <;> simp
    have := abs_add_le' h1 (Set.mem_ofPred.mp hb)
    simp only [Multiset.card_cons, Set.mem_ofPred, Nat.cast_add, Nat.cast_one]
    omega

/-- The constant term of `t ^ v` times the quotient of two products of differences. -/
def residue (N E : Multiset (Fin d × Fin d)) (v : Fin d → ℤ) : ℚ :=
  (mon v * (prodDiff N * (prodDiff E)⁻¹)).coeff 0

/-- The pairs of `E`, as edges of a graph. -/
private def edgeGraph (E : Multiset (Fin d × Fin d)) : SimpleGraph (Fin d) :=
  .fromRel fun i j ↦ (i, j) ∈ E

private theorem edgeGraph_adj {E : Multiset (Fin d × Fin d)} {i j : Fin d} :
    (edgeGraph E).Adj i j ↔ i ≠ j ∧ ((i, j) ∈ E ∨ (j, i) ∈ E) := SimpleGraph.fromRel_adj ..

private theorem card_le_of_connected {E : Multiset (Fin d × Fin d)} (h : (edgeGraph E).Connected) :
    d ≤ E.card + 1 := by
  classical
  have h1 := h.card_vert_le_card_edgeSet_add_one
  have h2 : (edgeGraph E).edgeSet ⊆
      ((E.map fun e ↦ s(e.1, e.2)).toFinset : Set (Sym2 (Fin d))) := by
    intro e
    induction e with | _ i j
    rw [SimpleGraph.mem_edgeSet, edgeGraph_adj]
    rintro ⟨_, h | h⟩
    · simpa using ⟨i, j, h, .inl ⟨rfl, rfl⟩⟩
    · simpa using ⟨j, i, h, .inr ⟨rfl, rfl⟩⟩
  have h3 := Nat.card_mono (finite_toSet _) h2
  rw [Nat.card_eq_card_finite_toFinset (finite_toSet _), finite_toSet_toFinset] at h3
  have h4 := (E.map fun e ↦ s(e.1, e.2)).toFinset_card_le
  rw [Multiset.card_map] at h4
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  omega

/-- If the graph of the denominator is not connected, then the constant term vanishes. -/
private theorem residue_eq_zero_of_not_connected (hd : 0 < d) {N E : Multiset (Fin d × Fin d)}
    (hne : ∀ e ∈ E, e.1 ≠ e.2) (hE : ¬ (edgeGraph E).Connected) {v : Fin d → ℤ}
    (hv : ∀ B : Finset (Fin d), B.Nonempty → B ≠ univ → (N.card + E.card : ℤ) < |∑ i ∈ B, v i|) :
    residue N E v = 0 := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i, j, hij⟩ : ∃ i j, ¬ (edgeGraph E).Reachable i j := by
    by_contra! h
    exact hE ⟨h⟩
  let B : Finset (Fin d) := {k | (edgeGraph E).Reachable i k}
  have hB : ∀ e ∈ E, e.1 ∈ B ↔ e.2 ∈ B := by
    intro e he
    have := (edgeGraph_adj.mpr ⟨hne e he, .inl he⟩).reachable
    simp only [B, mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ h.trans this, fun h ↦ h.trans this.symm⟩
  by_contra h
  have hdeg := (degIn_prodDiff B N).mul (degIn_prodDiff_inv hne hB)
    (T := {k | |k| ≤ N.card + E.card}) (fun a ha b hb ↦ abs_add_le' ha hb)
  rw [residue, coeff_mon_mul] at h
  have h1 := hdeg _ h
  have h2 : deg B (0 - toLex v) = -∑ i ∈ B, v i := by
    rw [zero_sub, deg, ← sum_neg_distrib]; rfl
  rw [Set.mem_ofPred, h2, abs_neg] at h1
  refine absurd h1 (not_le.mpr (hv B ⟨i, ?_⟩ fun h ↦ hij ?_))
  · simp [B]
  · simpa [B] using eq_univ_iff_forall.mp h j

private theorem residue_cons_self (N E : Multiset (Fin d × Fin d)) (v : Fin d → ℤ) (i : Fin d) :
    residue ((i, i) ::ₘ N) E v = 0 := by
  simp [residue, prodDiff, varDiff]

private theorem residue_cons_trans (N E : Multiset (Fin d × Fin d)) (v : Fin d → ℤ)
    (i j k : Fin d) :
    residue ((i, k) ::ₘ N) E v = residue ((i, j) ::ₘ N) E v + residue ((j, k) ::ₘ N) E v := by
  rw [residue, residue, residue, ← HahnSeries.coeff_add]
  congr 1
  simp only [prodDiff, Multiset.map_cons, Multiset.prod_cons, varDiff]
  ring

private theorem residue_cons_swap (N E : Multiset (Fin d × Fin d)) (v : Fin d → ℤ) (i j : Fin d) :
    residue ((i, j) ::ₘ N) E v = -residue ((j, i) ::ₘ N) E v := by
  rw [residue, residue, ← HahnSeries.coeff_neg]
  congr 1
  simp only [prodDiff, Multiset.map_cons, Multiset.prod_cons, varDiff]
  ring

private theorem residue_cons_cons {N E : Multiset (Fin d × Fin d)} {e : Fin d × Fin d}
    (he : e.1 ≠ e.2) (v : Fin d → ℤ) : residue (e ::ₘ N) (e ::ₘ E) v = residue N E v := by
  have := varDiff_ne_zero he
  rw [residue, residue]
  congr 2
  simp only [prodDiff, Multiset.map_cons, Multiset.prod_cons]
  rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ this, one_mul]

/-- A constant term vanishes if the number of factors of the denominator minus the number of
factors of the numerator is at most `d - 2` and the partial sums of the exponents are large. -/
private theorem residue_eq_zero (N : Multiset (Fin d × Fin d)) : ∀ {E : Multiset (Fin d × Fin d)},
    (∀ e ∈ E, e.1 ≠ e.2) → E.card + 1 < N.card + d → ∀ {v : Fin d → ℤ},
    (∀ B : Finset (Fin d), B.Nonempty → B ≠ univ → (N.card + E.card : ℤ) < |∑ i ∈ B, v i|) →
    residue N E v = 0 := by
  induction hn : N.card generalizing N with
  | zero =>
    intro E hne hcard v hv
    refine residue_eq_zero_of_not_connected (by omega) hne (fun h ↦ ?_) (by simpa [hn] using hv)
    have := card_le_of_connected h
    omega
  | succ n ih =>
    intro E hne hcard v hv
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | h
      · obtain ⟨e, _⟩ := Multiset.card_pos_iff_exists_mem.mp (hn.symm ▸ n.succ_pos : 0 < N.card)
        exact Fin.elim0 (‹Fin 0 × Fin 0›).1
      · exact h
    by_cases hE : (edgeGraph E).Connected
    swap
    · exact residue_eq_zero_of_not_connected hd hne hE (by simpa [hn] using hv)
    obtain ⟨⟨a, b⟩, hab⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < N.card by omega)
    obtain ⟨N, rfl⟩ := Multiset.exists_cons_of_mem hab
    rw [Multiset.card_cons, add_left_inj] at hn
    -- a factor of the numerator that is an edge cancels
    have hedge {i j : Fin d} (h : (i, j) ∈ E) : residue ((i, j) ::ₘ N) E v = 0 := by
      obtain ⟨E, rfl⟩ := Multiset.exists_cons_of_mem h
      rw [residue_cons_cons (hne _ h)]
      rw [Multiset.card_cons] at hcard hv
      refine ih N hn (fun e he ↦ hne e (Multiset.mem_cons_of_mem he)) (by omega)
        fun B h1 h2 ↦ lt_of_le_of_lt (by push_cast; omega) (hv B h1 h2)
    clear hab
    obtain ⟨p⟩ := hE.preconnected a b
    induction p with
    | nil => exact residue_cons_self ..
    | cons h p ihp =>
      rw [residue_cons_trans _ _ _ _ _ _, ihp, add_zero]
      rcases (edgeGraph_adj.mp h).2 with h | h
      · exact hedge h
      · rw [residue_cons_swap, hedge h, neg_zero]

private theorem residue_cons (N E : Multiset (Fin d × Fin d)) (v : Fin d → ℤ) (i j : Fin d) :
    residue ((i, j) ::ₘ N) E v =
      residue N E (v + Pi.single i 1) - residue N E (v + Pi.single j 1) := by
  rw [residue, residue, residue, ← HahnSeries.coeff_sub, mon_add, mon_add]
  congr 1
  simp only [prodDiff, Multiset.map_cons, Multiset.prod_cons, varDiff]
  ring

/-- Bounded shifts of the exponents with the same sum give the same constant term. -/
theorem residue_shift {N E : Multiset (Fin d × Fin d)} (hne : ∀ e ∈ E, e.1 ≠ e.2)
    (hcard : E.card < N.card + d) {K : ℤ} {v : Fin d → ℤ}
    (hv : ∀ B : Finset (Fin d), B.Nonempty → B ≠ univ →
      N.card + E.card + 2 + d * K < |∑ i ∈ B, v i|)
    {u u' : Fin d → ℤ} (hu : ∀ i, |u i| ≤ K) (hu' : ∀ i, |u' i| ≤ K)
    (hs : ∑ i, u i = ∑ i, u' i) : residue N E (v + u) = residue N E (v + u') := by
  classical
  induction hn : ∑ i, (u i - u' i).natAbs using Nat.strong_induction_on generalizing u with
  | _ n ih =>
  by_cases huu : u = u'
  · rw [huu]
  obtain ⟨i, hi⟩ : ∃ i, u' i < u i := by
    by_contra! h
    exact huu (funext fun i ↦ (sum_eq_sum_iff_of_le fun i _ ↦ h i).mp hs i (mem_univ i))
  obtain ⟨j, hj⟩ : ∃ j, u j < u' j := by
    by_contra! h
    exact huu (funext fun i ↦
      ((sum_eq_sum_iff_of_le fun i _ ↦ h i).mp hs.symm i (mem_univ i)).symm)
  have hij : i ≠ j := by rintro rfl; omega
  let w := u - Pi.single i 1
  have hw (k) : w k = u k - if k = i then 1 else 0 := by simp [w, Pi.single_apply]
  have hwj (k) : (w + Pi.single j 1 : Fin d → ℤ) k =
      u k - (if k = i then 1 else 0) + if k = j then 1 else 0 := by
    simp [w, Pi.single_apply]
  have h0 : residue ((i, j) ::ₘ N) E (v + w) = 0 := by
    refine residue_eq_zero _ hne (by rw [Multiset.card_cons]; omega) fun B h1 h2 ↦ ?_
    have h3 : |∑ k ∈ B, w k| ≤ d * K + 1 := by
      have h4 : |∑ k ∈ B, u k| ≤ d * K := by
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ ↦ hu k).trans ?_)
        rw [sum_const, nsmul_eq_mul]
        have : (B.card : ℤ) ≤ d := by simpa using B.card_le_univ
        exact mul_le_mul_of_nonneg_right this ((abs_nonneg _).trans (hu i))
      simp only [hw, sum_sub_distrib, sum_ite_eq']
      refine (abs_sub _ _).trans (add_le_add h4 ?_)
      split_ifs <;> simp
    have h5 := hv B h1 h2
    have h6 : ∑ k ∈ B, (v + w) k = ∑ k ∈ B, v k + ∑ k ∈ B, w k := sum_add_distrib
    have h7 := abs_sub_abs_le_abs_sub (∑ k ∈ B, v k) (-∑ k ∈ B, w k)
    rw [sub_neg_eq_add, abs_neg] at h7
    rw [h6, Multiset.card_cons]
    push_cast
    omega
  rw [residue_cons, sub_eq_zero, add_assoc, add_assoc] at h0
  rw [show u = w + Pi.single i 1 by simp [w], h0]
  refine ih _ ?_ (fun k ↦ ?_) ?_ rfl
  · rw [← hn]
    refine sum_lt_sum (fun k _ ↦ ?_) ⟨i, mem_univ i, ?_⟩
    · rw [hwj]
      by_cases hki : k = i
      · subst hki; simp only [ite_true, ite_eq_right hij]; omega
      · by_cases hkj : k = j
        · subst hkj; simp only [ite_true, ite_eq_right hki]; omega
        · simp [hki, hkj]
    · rw [hwj]; simp only [ite_true, ite_eq_right hij]; omega
  · have h1 := abs_le.mp (hu k)
    have h2 := abs_le.mp (hu' k)
    rw [hwj, abs_le]
    by_cases hki : k = i
    · subst hki; simp only [ite_true, ite_eq_right hij]; omega
    · by_cases hkj : k = j
      · subst hkj; simp only [ite_true, ite_eq_right hki]; omega
      · simpa [hki, hkj] using h1
  · simp [hwj, sum_add_distrib, sum_sub_distrib, hs]

end Expansion

section Block

variable {R : Type*} [CommRing R]

/-- The Vandermonde determinant of a finite ordered set. -/
theorem det_pow_card_gt {ι : Type*} [Fintype ι] [LinearOrder ι] (x : ι → R) :
    (Matrix.of fun p q : ι ↦ x p ^ #{r | q < r}).det =
      ∏ e : ι × ι with e.1 < e.2, (x e.1 - x e.2) := by
  let f : Fin (Fintype.card ι) ≃ ι :=
    Fin.revPerm.trans (Fintype.orderIsoFinOfCardEq ι rfl).toEquiv
  have hf (i j) : f i < f j ↔ j < i := by
    simp [f]
  have hcard (j) : #{r | f j < r} = (j : ℕ) := by
    rw [← Fin.card_Iio j]
    refine card_nbij' (fun r ↦ f.symm r) (fun i ↦ f i) ?_ ?_ ?_ ?_
    · intro r hr
      obtain ⟨i, rfl⟩ := f.surjective r
      simpa [hf] using hr
    · intro i hi
      simpa [hf] using hi
    · intro r _; simp
    · intro i _; simp
  rw [← Matrix.det_submatrix_equiv_self f]
  have h : (Matrix.of fun p q : ι ↦ x p ^ #{r | q < r}).submatrix f f =
      Matrix.vandermonde (x ∘ f) := by
    ext i j
    simp [hcard, Matrix.vandermonde]
  rw [h, Matrix.det_vandermonde, prod_sigma']
  refine prod_nbij' (fun e ↦ (f e.2, f e.1)) (fun e ↦ ⟨f.symm e.2, f.symm e.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro e he; simpa [hf] using he
  · intro e he
    obtain ⟨i, hi⟩ := f.surjective e.1
    obtain ⟨j, hj⟩ := f.surjective e.2
    simpa [← hi, ← hj, hf] using he
  · intro e _; simp
  · intro e _; simp
  · intro e _; rfl

/-- The number of later indices in the group of `p`, where `g` gives the group of an index. -/
def later (g : Fin d → ℤ) (p : Fin d) : ℕ := #{q | p < q ∧ g q = g p}

/-- The pairs of indices of one group. -/
def pairs (g : Fin d → ℤ) : Finset (Fin d × Fin d) := {e | e.1 < e.2 ∧ g e.1 = g e.2}

/-- The product of the Vandermonde factors of the groups as a signed sum of monomials. -/
private theorem prod_pairs (g : Fin d → ℤ) (x : Fin d → R) :
    ∏ e ∈ pairs g, (x e.1 - x e.2) =
      ∑ τ : Perm (Fin d) with ∀ p, g (τ p) = g p,
        (Perm.sign τ : ℤ) • ∏ p, x p ^ later g (τ p) := by
  let M : Matrix (Fin d) (Fin d) R := .of fun p q ↦ if g p = g q then x p ^ later g q else 0
  have hM : M.BlockTriangular g := fun p q h ↦ by simp [M, h.ne']
  have h1 : M.det = ∑ τ : Perm (Fin d) with ∀ p, g (τ p) = g p,
      (Perm.sign τ : ℤ) • ∏ p, x p ^ later g (τ p) := by
    rw [← Matrix.det_transpose, Matrix.det_apply, sum_filter]
    refine sum_congr rfl fun τ _ ↦ ?_
    split_ifs with h
    · rw [Units.smul_def]
      congr 1
      exact prod_congr rfl fun p _ ↦ by simp [M, h p]
    · push Not at h
      obtain ⟨p, hp⟩ := h
      rw [prod_eq_zero (mem_univ p) (by simp [M, hp.symm]), smul_zero]
  rw [← h1, hM.det, ← prod_fiberwise_of_maps_to (t := univ.image g) (g := fun e ↦ g e.1)
    fun e _ ↦ mem_image_of_mem g (mem_univ _)]
  refine prod_congr rfl fun a _ ↦ ?_
  have h2 : M.toSquareBlock g a = .of fun p q : {p // g p = a} ↦ x p ^ #{r | q < r} := by
    ext p q
    simp only [Matrix.toSquareBlock_def, M, Matrix.of_apply, p.2, q.2, ite_true, later]
    congr 1
    refine (card_nbij Subtype.val ?_ Subtype.val_injective.injOn ?_).symm
    · intro r hr
      simpa [r.2] using hr
    · intro r hr
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred] at hr
      exact ⟨⟨r, hr.2⟩, by simpa using (show q < ⟨r, hr.2⟩ from hr.1), rfl⟩
  rw [h2]
  refine Eq.trans ?_ ((det_pow_card_gt fun p : {p // g p = a} ↦ x p).symm.trans (by congr!))
  refine (prod_nbij (fun e : {p // g p = a} × {p // g p = a} ↦ (e.1.1, e.2.1)) ?_ ?_ ?_
    fun _ _ ↦ rfl).symm
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    simpa [pairs, e.1.2, e.2.2] using (show e.1.1 < e.2.1 from he)
  · intro e _ e' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  · intro e he
    simp only [pairs, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred] at he
    exact ⟨(⟨e.1, he.2⟩, ⟨e.2, he.1.2 ▸ he.2⟩),
      mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, he.1.1⟩), rfl⟩

end Block

section Alternants

theorem mon_sum {ι : Type*} (s : Finset ι) (w : ι → Fin d → ℤ) :
    mon (∑ h ∈ s, w h) = ∏ h ∈ s, mon (w h) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert h s hs ih => rw [sum_insert hs, prod_insert hs, mon_add, ih]

/-- The alternant with the exponents `x`. -/
def alt (x : Fin d → ℤ) : Series d := ∑ σ : Perm (Fin d), (Perm.sign σ : ℤ) • mon (x ∘ σ)

theorem alt_comp (x : Fin d → ℤ) (τ : Perm (Fin d)) :
    alt (x ∘ τ) = (Perm.sign τ : ℤ) • alt x := by
  rw [alt, alt, smul_sum, ← Equiv.sum_comp (Equiv.mulLeft τ⁻¹)]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [smul_smul, Equiv.coe_mulLeft, Perm.sign_mul, Perm.sign_inv, Units.val_mul]
  congr 2
  ext i
  simp

theorem alt_add_const (x : Fin d → ℤ) (c : ℤ) : alt (x + fun _ ↦ c) = mon (fun _ ↦ c) * alt x := by
  rw [alt, alt, mul_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [mul_smul_comm, ← mon_add]
  congr 2
  ext i
  simp [add_comm]

theorem prod_mon_single (y : Fin d → ℕ) (τ : Perm (Fin d)) (e : ℤ) :
    ∏ p, mon (Pi.single (τ p) e) ^ y p = mon fun i ↦ (y (τ⁻¹ i) : ℤ) * e := by
  have h (p : Fin d) : mon (Pi.single (τ p) e) ^ y p = mon (Pi.single (τ p) (y p * e)) := by
    rw [mon, HahnSeries.single_pow, one_pow, mon]
    congr 2
    refine ofLex.injective (funext fun i ↦ ?_)
    change y p • (Pi.single (τ p) e : Fin d → ℤ) i = _
    by_cases h : i = τ p <;> simp [h]
  rw [prod_congr rfl fun p _ ↦ h p, ← mon_sum]
  congr 1
  ext i
  rw [Finset.sum_apply, sum_eq_single (τ⁻¹ i)]
  · simp
  · intro p _ hp
    rw [Pi.single_eq_of_ne]
    rintro rfl
    simp at hp
  · simp

/-- The pairs of indices of one group after a permutation of the variables. -/
def movedPairs (g : Fin d → ℤ) (σ : Perm (Fin d)) : Multiset (Fin d × Fin d) :=
  (pairs g).val.map (Prod.map ⇑σ⁻¹ ⇑σ⁻¹)

private theorem prodDiff_movedPairs (g : Fin d → ℤ) (σ : Perm (Fin d)) :
    prodDiff (movedPairs g σ) = ∑ τ : Perm (Fin d) with ∀ p, g (τ p) = g p,
      (Perm.sign τ : ℤ) • mon ((fun p ↦ (later g p : ℤ)) ∘ τ ∘ σ) := by
  have := prod_pairs g fun p ↦ mon (Pi.single (σ⁻¹ p) 1)
  rw [prodDiff, movedPairs, Multiset.map_map]
  refine Eq.trans this (sum_congr rfl fun τ _ ↦ ?_)
  simp only [prod_mon_single (fun p ↦ later g (τ p)), inv_inv, mul_one]
  rfl

/-- The denominator of the bialternant formula. -/
theorem alt_later_zero : alt (fun p : Fin d ↦ (later 0 p : ℤ)) = prodDiff (pairs 0).val := by
  have := prodDiff_movedPairs (0 : Fin d → ℤ) 1
  rw [movedPairs, inv_one, Perm.coe_one, Prod.map_id, Multiset.map_id] at this
  simp [this, alt]

/-- The product of the signs of a family of permutations. -/
private def signs (σ : Role → Perm (Fin d)) : ℤ := ∏ h, (Perm.sign (σ h) : ℤ)

private theorem signs_mul (σ τ : Role → Perm (Fin d)) : signs (σ * τ) = signs σ * signs τ := by
  simp [signs, prod_mul_distrib]

/-- The permutations that preserve the groups of every list. -/
private def young (g : Role → Fin d → ℤ) : Finset (Role → Perm (Fin d)) :=
  Fintype.piFinset fun h ↦ {τ | ∀ p, g h (τ p) = g h p}

private theorem mem_young {g : Role → Fin d → ℤ} {τ : Role → Perm (Fin d)} :
    τ ∈ young g ↔ ∀ h p, g h (τ h p) = g h p := by simp [young]

private theorem prod_alt (x : Role → Fin d → ℤ) :
    ∏ h, alt (x h) = ∑ σ : Role → Perm (Fin d), signs σ • mon (∑ h, x h ∘ σ h) := by
  simp only [alt, prod_univ_sum, Fintype.piFinset_univ, mon_sum, signs, prod_smul]

private theorem prodDiff_sum_movedPairs (g : Role → Fin d → ℤ) (σ : Role → Perm (Fin d)) :
    prodDiff (∑ h, movedPairs (g h) (σ h)) = ∑ τ ∈ young g,
      signs τ • mon (∑ h, (fun p ↦ (later (g h) p : ℤ)) ∘ τ h ∘ σ h) := by
  have h1 : prodDiff (∑ h, movedPairs (g h) (σ h)) = ∏ h, prodDiff (movedPairs (g h) (σ h)) := by
    simp only [prodDiff, ← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]
  simp only [h1, prodDiff_movedPairs, prod_univ_sum, mon_sum, signs, prod_smul, young]

/-- Summing alternants over the changes of two entries in given groups gives the Vandermonde
factors of the groups. -/
private theorem card_young_smul_sum {g E : Role → Fin d → ℤ}
    (hE : ∀ h p q, g h p = g h q → E h p = E h q)
    (α β : Role × ℤ) (a b : ℤ) :
    (young g).card • ∑ p with g α.1 p = α.2, ∑ q with g β.1 q = β.2,
      ∏ h, alt ((E + (fun h p ↦ (later (g h) p : ℤ)) + entryVector α.1 p a +
        entryVector β.1 q b) h) =
    ∑ p with g α.1 p = α.2, ∑ q with g β.1 q = β.2, ∑ σ : Role → Perm (Fin d),
      signs σ • (mon (∑ h, (E + entryVector α.1 p a + entryVector β.1 q b) h ∘ σ h) *
        prodDiff (∑ h, movedPairs (g h) (σ h))) := by
  have hsum (τ) (hτ : τ ∈ young g) :
      ∑ p with g α.1 p = α.2, ∑ q with g β.1 q = β.2, ∑ σ : Role → Perm (Fin d),
        signs σ • (mon (∑ h, (E + entryVector α.1 p a + entryVector β.1 q b) h ∘ σ h) *
          signs τ • mon (∑ h, (fun p ↦ (later (g h) p : ℤ)) ∘ τ h ∘ σ h)) =
      ∑ p with g α.1 p = α.2, ∑ q with g β.1 q = β.2,
        ∏ h, alt ((E + (fun h p ↦ (later (g h) p : ℤ)) + entryVector α.1 p a +
          entryVector β.1 q b) h) := by
    rw [mem_young] at hτ
    have key (p q : Fin d) (σ : Role → Perm (Fin d)) :
        signs σ • (mon (∑ h, (E + entryVector α.1 p a + entryVector β.1 q b) h ∘ σ h) *
          signs τ • mon (∑ h, (fun p ↦ (later (g h) p : ℤ)) ∘ τ h ∘ σ h)) =
        signs (τ * σ) • mon (∑ h, (E + (fun h p ↦ (later (g h) p : ℤ)) +
          entryVector α.1 (τ α.1 p) a + entryVector β.1 (τ β.1 q) b) h ∘ (τ * σ) h) := by
      rw [mul_smul_comm, smul_smul, ← mon_add, ← sum_add_distrib, signs_mul, mul_comm (signs σ)]
      congr 2
      refine sum_congr rfl fun h _ ↦ funext fun i ↦ ?_
      simp only [Pi.add_apply, Function.comp_apply, Pi.mul_apply, Perm.mul_apply, entryVector_apply]
      rw [hE h _ _ (hτ h (σ h i))]
      have hh (h' : Role) (p : Fin d) : (h = h' ∧ τ h (σ h i) = τ h' p) ↔ (h = h' ∧ σ h i = p) := by
        constructor
        · rintro ⟨rfl, h2⟩; exact ⟨rfl, (τ h).injective h2⟩
        · rintro ⟨rfl, h2⟩; exact ⟨rfl, congrArg _ h2⟩
      simp only [hh]
      ring
    simp only [key, prod_alt]
    have hre (α : Role × ℤ) (F : Fin d → Series d) :
        ∑ p with g α.1 p = α.2, F (τ α.1 p) = ∑ p with g α.1 p = α.2, F p :=
      sum_equiv (τ α.1) (fun p ↦ by simp [hτ]) fun _ _ ↦ rfl
    refine Eq.trans ?_ (hre α _)
    refine sum_congr rfl fun p _ ↦ ?_
    refine Eq.trans ?_ (hre β _)
    refine sum_congr rfl fun q _ ↦ ?_
    exact Equiv.sum_comp (Equiv.mulLeft τ) fun σ ↦ signs σ • mon (∑ h, (E +
      (fun h p ↦ (later (g h) p : ℤ)) + entryVector α.1 (τ α.1 p) a +
        entryVector β.1 (τ β.1 q) b) h ∘ σ h)
  rw [← sum_const, ← sum_congr rfl hsum, sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [prodDiff_sum_movedPairs, mul_sum, smul_sum]

/-- The constant term that gives the coefficient of a rectangle in the product of the Schur
functions with the exponents `x`, multiplied by the full monomial of exponent `c`. -/
def altResidue (x : Role → Fin d → ℤ) (c : ℤ) : ℚ :=
  (mon (fun _ ↦ c) * (∏ h, alt (x h)) * (prodDiff (pairs 0).val)⁻¹).coeff 0

/-- Sums of constant terms agree if they agree for every assignment of the variables. -/
theorem sum_altResidue_congr {g E E' : Role → Fin d → ℤ}
    (hE : ∀ h p q, g h p = g h q → E h p = E h q)
    (hE' : ∀ h p q, g h p = g h q → E' h p = E' h q) (α β : Role × ℤ) {a b c a' b' c' : ℤ}
    (h : ∀ p q, g α.1 p = α.2 → g β.1 q = β.2 → ∀ σ : Role → Perm (Fin d),
      residue (∑ h, movedPairs (g h) (σ h)) (pairs 0).val
        (∑ h, (E + entryVector α.1 p a + entryVector β.1 q b) h ∘ σ h + fun _ ↦ c) =
      residue (∑ h, movedPairs (g h) (σ h)) (pairs 0).val
        (∑ h, (E' + entryVector α.1 p a' + entryVector β.1 q b') h ∘ σ h + fun _ ↦ c')) :
    ∑ p with g α.1 p = α.2, ∑ q with g β.1 q = β.2,
      altResidue (E + (fun h p ↦ (later (g h) p : ℤ)) + entryVector α.1 p a +
        entryVector β.1 q b) c =
    ∑ p with g α.1 p = α.2, ∑ q with g β.1 q = β.2,
      altResidue (E' + (fun h p ↦ (later (g h) p : ℤ)) + entryVector α.1 p a' +
        entryVector β.1 q b') c' := by
  let L (c : ℤ) : Series d →+ ℚ := AddMonoidHom.mk'
    (fun x ↦ (mon (fun _ ↦ c) * x * (prodDiff (pairs 0).val)⁻¹).coeff 0) fun x y ↦ by
      rw [mul_add, add_mul, HahnSeries.coeff_add]
  have key {E : Role → Fin d → ℤ} (hE : ∀ h p q, g h p = g h q → E h p = E h q) (a b c : ℤ) :
      (young g).card • ∑ p with g α.1 p = α.2, ∑ q with g β.1 q = β.2,
        altResidue (E + (fun h p ↦ (later (g h) p : ℤ)) + entryVector α.1 p a +
        entryVector β.1 q b) c =
      ∑ p with g α.1 p = α.2, ∑ q with g β.1 q = β.2, ∑ σ : Role → Perm (Fin d), signs σ •
        residue (∑ h, movedPairs (g h) (σ h)) (pairs 0).val
          (∑ h, (E + entryVector α.1 p a + entryVector β.1 q b) h ∘ σ h + fun _ ↦ c) := by
    have h1 := congrArg (L c) (card_young_smul_sum hE α β a b)
    simp only [map_sum, map_nsmul, map_zsmul] at h1
    refine h1.trans (sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ sum_congr rfl fun σ _ ↦ ?_)
    rw [residue, mon_add, mul_comm (mon _) (mon fun _ ↦ c)]
    simp only [L, AddMonoidHom.mk'_apply, mul_assoc]
  have hpos : (young g).card ≠ 0 :=
    card_ne_zero_of_mem (mem_young.mpr fun _ _ ↦ rfl : (1 : Role → Perm (Fin d)) ∈ young g)
  refine smul_right_injective ℚ hpos ?_
  change (young g).card • _ = (young g).card • _
  rw [key hE, key hE']
  refine sum_congr rfl fun p hp ↦ sum_congr rfl fun q hq ↦ sum_congr rfl fun σ _ ↦ ?_
  rw [h p q (mem_filter.mp hp).2 (mem_filter.mp hq).2 σ]

end Alternants

end SchurResidue

end QtSelection.ContentRule
