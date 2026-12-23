import QtSelection.ContentRule.RowPairing
import QtSelection.ContentRule.SplitValues

/-!
# The form `E` and the operator of a stretched triple

Three lists of integers are given, and `M` is a large even number. The changed lists are the lists
of column lengths of a triple, whose rows are about `M ^ 2` times as many. We stretch a vector on
the rows, apply the operator of the changed triple at the stretched leg and sample the values. We
compute the form `E` of a vector and the result.

The form `E` is a bracket with a test vector on the stretched rows. The first sum in the bracket
of the operator has only one nonzero term in every interval of `M ^ 2` rows. In the second
derivative we may subtract the first value `u` of the given vector. Then the numbers less than `d`
in the output do not contribute, and the remaining terms are given by a pair of elements of the
three lists. The values of the two vectors at the elements depend only on the groups, except when
the same element is moved twice. So the sum of the terms is given by the sums of the coefficients
over the groups.
-/

noncomputable section

namespace QtSelection.ContentRule

open Finset

variable {d N : ℕ}

section Rows

private theorem extendRow_natCast (z : Role × Fin N → ℂ) (r : Role) {i : ℕ} (h : i < N) :
    extendRow z r i = z (r, ⟨i, h⟩) := dite_eq_left ⟨Int.natCast_nonneg _, h⟩

private theorem extendRow_val (z : Role × Fin N → ℂ) (r : Role) (i : Fin N) :
    extendRow z r (i : ℕ) = z (r, i) := extendRow_natCast z r i.2

private theorem extendRow_of_neg (z : Role × Fin N → ℂ) (r : Role) {i : ℤ} (h : i < 0) :
    extendRow z r i = 0 := dite_eq_right (by omega)

private theorem extendRow_of_le (z : Role × Fin N → ℂ) (r : Role) {i : ℤ} (h : N ≤ i) :
    extendRow z r i = 0 := dite_eq_right (by omega)

/-- The value at the next row for the inputs and at the same row for the output. -/
def nextValue (v : Role × Fin N → ℂ) (r : Role) (i : ℤ) : ℂ :=
  extendRow v r (if r = .output then i else i + 1)

private theorem ediv_eq {P x k : ℤ} (h₁ : P * k ≤ x) (h₂ : x < P * k + P) : x / P = k := by
  have hP : 0 < P := by omega
  refine le_antisymm (Int.lt_add_one_iff.mp ((Int.ediv_lt_iff_lt_mul hP).mpr ?_))
    ((Int.le_ediv_iff_mul_le hP).mpr (by linarith))
  linarith

/-- The values of the stretched vector. -/
private theorem extendRow_stretchRows {M : ℕ} (w : Role × Fin N → ℂ) (r : Role) {i k : ℤ}
    (hi : 0 ≤ i) (h₁ : (M : ℤ) ^ 2 * k ≤ i + (M ^ 2 / 4 : ℕ))
    (h₂ : i + (M ^ 2 / 4 : ℕ) < (M : ℤ) ^ 2 * k + M ^ 2) :
    extendRow (stretchRows M N w) r i = extendRow w r k := by
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  obtain rfl := ediv_eq h₁ h₂
  have h₃ : (i + (M ^ 2 / 4 : ℕ) : ℤ) / M ^ 2 = ((i + M ^ 2 / 4) / M ^ 2 : ℕ) := by push_cast; rfl
  rw [h₃]
  by_cases h : i < M ^ 2 * N
  · rw [extendRow_natCast _ _ h]
    simp only [stretchRows, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h'
    · rw [extendRow_natCast _ _ h']
    · rw [extendRow_of_le _ _ (by exact_mod_cast not_lt.mp h')]
  · rw [extendRow_of_le _ _ (by exact_mod_cast not_lt.mp h), extendRow_of_le]
    have hM : 0 < M ^ 2 := by
      have : (0 : ℤ) < M ^ 2 := by omega
      exact_mod_cast this
    rw [Nat.cast_le, Nat.le_div_iff_mul_le hM, mul_comm]
    omega

private theorem extendRow_sampleRows (M : ℕ) (y : Role × Fin (M ^ 2 * N) → ℂ) (r : Role) (i : ℕ) :
    extendRow (sampleRows M N y) r i = extendRow y r (M ^ 2 * i + M ^ 2 / 4 : ℕ) := by
  by_cases h : i < N
  · rw [extendRow_natCast _ _ h]
    simp only [sampleRows, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h'
    · rw [extendRow_natCast _ _ h']
    · rw [extendRow_of_le _ _ (by exact_mod_cast not_lt.mp h')]
  · rw [extendRow_of_le _ _ (by exact_mod_cast not_lt.mp h), extendRow_of_le]
    have := Nat.mul_le_mul_left (M ^ 2) (not_lt.mp h)
    exact_mod_cast (by omega)

private theorem sum_range_blocks (P n : ℕ) (X : ℕ → ℂ) :
    ∑ k ∈ range (P * n), X k = ∑ i ∈ range n, ∑ y ∈ range P, X (P * i + y) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- The form `E` in terms of the differences of the second vector. -/
private theorem rowForm_eq_sum (v x : Role × Fin N → ℂ)
    (hx : ∀ (i : Fin N) r r', i.val = 0 → x (r, i) = x (r', i)) :
    rowForm rowPosition ℂ v x =
      -∑ r, ∑ i ∈ range N, roleSign r * nextValue v r i * rowDrop x r i := by
  rw [rowForm_rowPosition, Fintype.sum_prod_type, ← sum_neg_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  by_cases hr : r = .output
  · subst hr
    rw [← Fin.sum_univ_eq_sum_range, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    have h : rowBefore x (.output, i) = extendRow x .output (i + 1 : ℕ) := by
      rw [rowBefore]
      split_ifs with h
      · rw [extendRow_natCast _ _ h]
      · rw [extendRow_of_le _ _ (by exact_mod_cast not_lt.mp h)]
    simp only [h, nextValue, rowDrop, roleSign, ite_true, extendRow_val]
    push_cast
    ring
  · have hσ : (roleSign r : ℂ) = 1 := by cases r <;> simp_all [roleSign]
    have h (i : Fin N) : v (r, i) * (x (r, i) - rowBefore x (r, i)) =
        extendRow v r (i : ℕ) * (extendRow x r (i : ℕ) - extendRow x r (i - 1 : ℕ)) := by
      have h₁ : rowBefore x (r, i) = extendRow x r (i.val - 1 : ℕ) := by
        have h₂ : rowBefore x (r, i) =
            if i.val = 0 then x (.output, i) else x (r, ⟨i - 1, by omega⟩) := by
          cases r <;> first | rfl | exact absurd rfl hr
        rw [h₂]
        split_ifs with h
        · rw [hx i _ r h, extendRow_natCast _ _ (by omega)]
          congr 2
          exact Fin.ext (by dsimp only; omega)
        · rw [extendRow_natCast]
      rw [h₁, extendRow_val, extendRow_val]
    simp only [h, hσ, nextValue, hr, ite_false, one_mul, rowDrop]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ extendRow v r i * (extendRow x r i -
      extendRow x r (i - 1 : ℕ))), ← sub_eq_zero, sub_neg_eq_add]
    rcases N with _ | N
    · simp
    · have h₁ : extendRow v r ((N : ℕ) + 1) = 0 := extendRow_of_le _ _ (by push_cast; rfl)
      rw [sum_range_succ', sum_range_succ, h₁]
      simp only [Nat.zero_sub, sub_self, mul_zero, add_zero, zero_mul, Nat.add_sub_cancel,
        ← sum_add_distrib]
      refine sum_eq_zero fun i _ ↦ ?_
      push_cast
      ring

/-- The vector on the stretched rows that computes the form `E` with `v`. -/
private def testRows (M N : ℕ) (v : Role × Fin N → ℂ) : Role × Fin (M ^ 2 * N) → ℂ := fun p ↦
  if p.2 < M ^ 2 / 4 then 0 else -nextValue v p.1 ((p.2 - M ^ 2 / 4) / M ^ 2 : ℕ)

private theorem extendRow_testRows {M : ℕ} (v : Role × Fin N → ℂ) (r : Role) {i k : ℤ}
    (hk : 0 ≤ k) (h₀ : i < (M : ℤ) ^ 2 * N) (h₁ : (M : ℤ) ^ 2 * k + (M ^ 2 / 4 : ℕ) ≤ i)
    (h₂ : i < (M : ℤ) ^ 2 * k + M ^ 2 + (M ^ 2 / 4 : ℕ)) :
    extendRow (testRows M N v) r i = -nextValue v r k := by
  have hi : 0 ≤ i := (by positivity : (0 : ℤ) ≤ (M : ℤ) ^ 2 * k + (M ^ 2 / 4 : ℕ)).trans h₁
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  have h₃ : M ^ 2 * k + M ^ 2 / 4 ≤ i := by exact_mod_cast h₁
  have h₄ : i < M ^ 2 * k + M ^ 2 + M ^ 2 / 4 := by exact_mod_cast h₂
  rw [extendRow_natCast _ _ (by exact_mod_cast h₀), testRows, ite_eq_right (by dsimp only; omega)]
  congr 3
  dsimp only
  exact Nat.div_eq_of_lt_le (by rw [mul_comm]; omega) (by rw [mul_comm, Nat.mul_succ]; omega)

/-- The form `E` of `v` and a sampled vector is a bracket with the test vector. -/
private theorem rowForm_sampleRows (M : ℕ) (v : Role × Fin N → ℂ) (y : Role × Fin (M ^ 2 * N) → ℂ)
    (hy : ∀ (i : Fin N) r r', i.val = 0 → sampleRows M N y (r, i) = sampleRows M N y (r', i)) :
    rowForm rowPosition ℂ v (sampleRows M N y) = rowBracket y (testRows M N v) := by
  rw [rowForm_eq_sum v _ hy, rowBracket, Fintype.sum_prod_type, ← sum_neg_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  let X (k : ℕ) : ℂ := roleSign r * rowDrop y r k *
    if k < M ^ 2 / 4 then 0 else -nextValue v r ((k - M ^ 2 / 4) / M ^ 2 : ℕ)
  have hX (k) (hk : M ^ 2 * N ≤ k) : X k = 0 := by
    have hk' : ((M ^ 2 * N : ℕ) : ℤ) ≤ k := by exact_mod_cast hk
    have : rowDrop y r k = 0 := by
      rw [rowDrop, extendRow_of_le _ _ hk', extendRow_of_le _ _ (by omega), sub_zero]
    simp only [X, this, mul_zero, zero_mul]
  change _ = ∑ k : Fin (M ^ 2 * N), X k
  rw [Fin.sum_univ_eq_sum_range X, ← eventually_constant_sum hX (Nat.le_add_left _ (M ^ 2 / 4)),
    sum_range_add, sum_eq_zero (s := range (M ^ 2 / 4)) fun k hk ↦ by
      simp only [X, ite_eq_left (mem_range.mp hk), mul_zero],
    zero_add, sum_range_blocks, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have h (k) (hk : k ∈ range (M ^ 2)) : X (M ^ 2 / 4 + (M ^ 2 * i + k)) =
      -(roleSign r * nextValue v r i) * (extendRow y r (M ^ 2 * i + M ^ 2 / 4 + k : ℕ) -
        extendRow y r (M ^ 2 * i + M ^ 2 / 4 + (k + 1) : ℕ)) := by
    have hk := mem_range.mp hk
    have h₁ : (M ^ 2 / 4 + (M ^ 2 * i + k) - M ^ 2 / 4) / M ^ 2 = i := by
      rw [Nat.add_sub_cancel_left, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, add_zero]
    simp only [X, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), h₁, rowDrop]
    rw [show M ^ 2 / 4 + (M ^ 2 * i + k) = M ^ 2 * i + M ^ 2 / 4 + k by ring, ← add_assoc]
    push_cast
    ring
  have h₁ := extendRow_sampleRows M y r (i + 1)
  push_cast at h₁
  rw [sum_congr rfl h, ← mul_sum,
    sum_range_sub' fun k ↦ extendRow y r (M ^ 2 * i + M ^ 2 / 4 + k : ℕ), rowDrop,
    extendRow_sampleRows, h₁, add_zero,
    show M ^ 2 * i + M ^ 2 / 4 + M ^ 2 = M ^ 2 * (i + 1) + M ^ 2 / 4 by ring]
  push_cast
  ring

end Rows

section Operator

private theorem rowDrop_operator (S : DiagramTriple) (L : ℕ) (τ : SplitIndex d → ℤ)
    (z : Role × Fin N → ℂ) (p : Role × Fin N) :
    roleSign p.1 * rowDrop (rawOperator S L τ z) p.1 (p.2 : ℕ) =
      roleSign p.1 * ((S.diagram p.1).rowLen p.2 - (S.diagram p.1).rowLen (p.2 + L + 1) : ℤ) *
        rowDrop z p.1 (p.2 : ℕ) + mixedValue L τ z (Pi.single p 1) := by
  obtain ⟨r, i⟩ := p
  have hσ : (roleSign r : ℂ) * roleSign r = 1 := by cases r <;> simp [roleSign]
  let F (k : ℕ) : ℂ := if h : k < N then roleSign r *
    ((S.diagram r).rowLen k - (S.diagram r).rowLen (k + L + 1) : ℤ) * rowDrop z r (k : ℕ) +
      mixedValue L τ z (Pi.single (r, ⟨k, h⟩) 1) else 0
  have h (j : ℕ) (hj : j ≤ N) : extendRow (rawOperator S L τ z) r j =
      roleSign r * ∑ k ∈ Ico j N, F k := by
    rcases hj.lt_or_eq with hj | rfl
    · have h₁ : Ico j N = {k ∈ range N | j ≤ k} := by ext k; simp [and_comm]
      rw [extendRow_natCast _ _ hj, rawOperator, h₁, sum_filter, sum_filter,
        ← Fin.sum_univ_eq_sum_range fun k ↦ if j ≤ k then F k else 0]
      refine congrArg _ (sum_congr rfl fun k _ ↦ if_congr Fin.le_def ?_ rfl)
      simp only [F, k.2, dite_true]
    · simp [extendRow_of_le]
  have h₁ := h (i + 1) i.2
  push_cast at h₁
  rw [rowDrop, h i i.2.le, h₁, sum_eq_sum_Ico_succ_bot i.2]
  simp only [F, i.2, dite_true]
  linear_combination (roleSign r * ((S.diagram r).rowLen i - (S.diagram r).rowLen (i + L + 1) : ℤ) *
    rowDrop z r (i : ℕ) + mixedValue L τ z (Pi.single (r, i) 1)) * hσ

private theorem sum_mixedValue_single (L : ℕ) (τ : SplitIndex d → ℤ) (z w : Role × Fin N → ℂ) :
    ∑ p, mixedValue L τ z (Pi.single p 1) * w p = mixedValue L τ z w := by
  have h (r : Role) (i : ℤ) :
      ∑ p, extendRow (Pi.single p 1 : Role × Fin N → ℂ) r i * w p = extendRow w r i := by
    unfold extendRow
    split_ifs with hi
    · simp [Pi.single_apply]
    · simp
  simp only [mixedValue, sum_mul, ← h, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun q _ ↦ sum_congr rfl fun k _ ↦ by ring

/-- The defining equation of the operator. -/
private theorem rowBracket_operator (S : DiagramTriple) (L : ℕ) (τ : SplitIndex d → ℤ)
    (z w : Role × Fin N → ℂ) :
    rowBracket (rawOperator S L τ z) w = ∑ p : Role × Fin N, roleSign p.1 *
      ((S.diagram p.1).rowLen p.2 - (S.diagram p.1).rowLen (p.2 + L + 1) : ℤ) *
        rowDrop z p.1 (p.2 : ℕ) * w p + mixedValue L τ z w := by
  simp only [rowBracket, rowDrop_operator, add_mul, sum_add_distrib, sum_mixedValue_single]

end Operator

section Exponents

private theorem roleSign_eq (r : Role) : roleSign r = if r = .output then -1 else 1 := by
  cases r <;> rfl

/-- The index of the exponent given by an entry of one of three lists. -/
private def listIndex : Role → Fin d → SplitIndex d
  | .left, p => ⟨.left, p⟩
  | .right, p => ⟨.right, p⟩
  | .output, p => ⟨.output, Fin.castAdd d p.rev⟩

/-- The index of one of the exponents less than `d`. -/
private def fixedIndex (p : Fin d) : SplitIndex d := ⟨.output, Fin.natAdd d p⟩

private theorem listIndex_fst (h : Role) (p : Fin d) : (listIndex h p).1 = h := by cases h <;> rfl

private theorem sum_splitIndex (F : SplitIndex d → ℂ) :
    ∑ p, F p = ∑ h, ∑ p, F (listIndex h p) + ∑ p, F (fixedIndex p) := by
  have h₁ (f : Role → ℂ) : ∑ h, f h = f .left + f .right + f .output := by
    simp [univ, Fintype.elems, Role.all, add_assoc]
  have h₂ : ∑ p : Fin (splitWidth d .output), F ⟨.output, p⟩ =
      ∑ p : Fin d, F (listIndex .output p) + ∑ p, F (fixedIndex p) :=
    (Fin.sum_univ_add fun p : Fin (d + d) ↦ F ⟨.output, p⟩).trans
      (congrArg (· + _) (Equiv.sum_comp Fin.revPerm fun p : Fin d ↦
        F ⟨.output, Fin.castAdd d p⟩).symm)
  rw [Fintype.sum_sigma, h₁, h₁, h₂, ← add_assoc]
  rfl

private theorem joinedExponents_listIndex (n : ℤ) (x : Role → Fin d → ℤ) (h : Role) (p : Fin d) :
    joinedExponents n x (listIndex h p) = if h = .output then n - 1 - x h p else x h p := by
  cases h
  · rfl
  · rfl
  · exact (Fin.append_left ..).trans (by simp)

private theorem joinedExponents_fixedIndex (n : ℤ) (x : Role → Fin d → ℤ) (p : Fin d) :
    joinedExponents n x (fixedIndex p) = p.rev := Fin.append_right ..

private theorem moveExponent_self (τ : SplitIndex d → ℤ) (p : SplitIndex d) (a : ℤ) :
    moveExponent τ p a p = τ p + roleSign p.1 * a := by simp [moveExponent]

private theorem moveExponent_joinedExponents (n : ℤ) (x : Role → Fin d → ℤ) (h : Role) (p : Fin d)
    (a : ℤ) : moveExponent (joinedExponents n x) (listIndex h p) a =
      joinedExponents n (x + entryVector h p a) := by
  have key (h' : Role) (q : Fin d) : listIndex h' q = listIndex h p ↔ h' = h ∧ q = p := by
    constructor
    · intro h₁
      obtain rfl : h' = h := by rw [← listIndex_fst h' q, h₁, listIndex_fst]
      have h₂ : ∀ {a b : SplitIndex d}, a = b → HEq a.2 b.2 := by rintro _ _ rfl; rfl
      refine ⟨rfl, ?_⟩
      cases h'
      · exact eq_of_heq (h₂ h₁)
      · exact eq_of_heq (h₂ h₁)
      · exact Fin.rev_injective (Fin.castAdd_injective d d (eq_of_heq (h₂ h₁)))
    · rintro ⟨rfl, rfl⟩; rfl
  have key' (q : Fin d) : fixedIndex q ≠ listIndex h p := by
    intro h₁
    obtain rfl : h = .output := by rw [← listIndex_fst h p, ← h₁, fixedIndex]
    have h₂ : d + q.val = p.rev.val :=
      congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h₁).2)
    omega
  have h₁ (h' : Role) (q : Fin d) : moveExponent (joinedExponents n x) (listIndex h p) a
      (listIndex h' q) = joinedExponents n (x + entryVector h p a) (listIndex h' q) := by
    simp only [moveExponent, joinedExponents_listIndex, Pi.add_apply, Pi.single_apply, key,
      entryVector_apply, listIndex_fst, roleSign_eq]
    by_cases h₂ : h' = h ∧ q = p
    · obtain ⟨rfl, rfl⟩ := h₂
      simp only [and_self, ite_true]
      split_ifs <;> ring
    · simp only [h₂, ite_false, add_zero]
  funext ⟨r, i⟩
  cases r
  · exact h₁ .left i
  · exact h₁ .right i
  · refine Fin.addCases (fun q ↦ ?_) (fun q ↦ ?_) i
    · have := h₁ .output q.rev
      rwa [listIndex, Fin.rev_rev] at this
    · change moveExponent _ _ _ (fixedIndex q) = joinedExponents _ _ (fixedIndex q)
      rw [moveExponent, Pi.add_apply, Pi.single_eq_of_ne (key' q), add_zero,
        joinedExponents_fixedIndex, joinedExponents_fixedIndex]

/-- The second derivative for joined exponents in terms of the coefficients of a rectangle. The
number `u` is the value of `z` at the first `d` rows of the output. -/
private theorem mixedValue_joinedExponents
    (hRect : ∀ {n : ℤ}, 2 * d ≤ n → ∀ {x : Role → Fin d → ℤ},
      (∀ p, 0 ≤ x .output p ∧ x .output p ≤ n - 1 - d) →
        splitValue (joinedExponents n x) = rectangleCoefficient n x)
    (hPower : ∀ {τ : SplitIndex d → ℤ}, (∀ p, 0 ≤ τ ⟨.output, p⟩) → ∀ L : ℕ,
      ∑ q, roleSign q.1 * splitValue (moveExponent τ q (-L)) = 0)
    {n : ℤ} (hn : 2 * d ≤ n) {L : ℕ} (hL : d ≤ L) {x : Role → Fin d → ℤ}
    (hx : ∀ p, L ≤ x .output p ∧ x .output p + L + 1 ≤ n - 1 - d) {z : Role × Fin N → ℂ} {u : ℂ}
    (hz : ∀ i : ℤ, 0 ≤ i → i < d → extendRow z .output i = u) (w : Role × Fin N → ℂ) :
    mixedValue L (joinedExponents n x) z w = ∑ h, ∑ p, ∑ h', ∑ q, roleSign h * roleSign h' *
      extendRow w h (if h = .output then n - 1 - x h p - (L + 1) else x h p) *
      (extendRow z h' (if h' = .output then n - 1 - (x + entryVector h p (L + 1)) h' q else
        (x + entryVector h p (L + 1)) h' q - L) - u) *
      (rectangleCoefficient n (x + entryVector h p (L + 1) + entryVector h' q (-L)) : ℂ) := by
  have hLd : (d : ℤ) ≤ L := by exact_mod_cast hL
  rw [mixedValue, sum_splitIndex, sum_eq_zero (s := univ (α := Fin d)) fun p _ ↦ ?_, add_zero]
  swap
  · refine sum_eq_zero fun q _ ↦ ?_
    rw [extendRow_of_neg w, mul_zero, zero_mul, zero_mul]
    rw [moveExponent_self, joinedExponents_fixedIndex]
    have := p.rev.isLt
    simp only [fixedIndex, roleSign]
    omega
  refine sum_congr rfl fun h _ ↦ sum_congr rfl fun p _ ↦ ?_
  have h₁ : min (joinedExponents n x (listIndex h p))
      (moveExponent (joinedExponents n x) (listIndex h p) (L + 1) (listIndex h p)) =
      if h = .output then n - 1 - x h p - (L + 1) else x h p := by
    rw [moveExponent_self, joinedExponents_listIndex, listIndex_fst, roleSign_eq]
    split_ifs <;> omega
  simp only [h₁, listIndex_fst]
  simp only [moveExponent_joinedExponents]
  set x' := x + entryVector h p (L + 1) with hx'
  have hx₁ (q) : L ≤ x' .output q ∧ x' .output q ≤ n - 1 - d := by
    have := hx q
    simp only [hx', Pi.add_apply, entryVector_apply]
    split_ifs <;> omega
  have hp := hPower (τ := joinedExponents n x') (fun q ↦ by
    refine Fin.addCases (fun q ↦ ?_) (fun q ↦ ?_) q
    · have h₂ := hx₁ q.rev
      have h₃ := joinedExponents_listIndex n x' .output q.rev
      rw [listIndex, Fin.rev_rev] at h₃
      rw [h₃]
      simp only [ite_true]
      omega
    · exact (Int.natCast_nonneg _).trans_eq (joinedExponents_fixedIndex n x' q).symm) L
  have hp' : ∑ q, (roleSign q.1 : ℂ) *
      (splitValue (moveExponent (joinedExponents n x') q (-L)) : ℂ) = 0 := by
    exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) hp
  set A := (roleSign h : ℂ) * extendRow w h (if h = .output then n - 1 - x h p - (L + 1) else x h p)
  have h₂ := congrArg (A * u * ·) hp'
  simp only [mul_zero, mul_sum] at h₂
  rw [← sub_zero (∑ q, _), ← h₂, ← sum_sub_distrib, sum_splitIndex,
    sum_eq_zero (s := univ (α := Fin d)) fun q _ ↦ ?_, add_zero]
  · refine sum_congr rfl fun h' _ ↦ sum_congr rfl fun q _ ↦ ?_
    have h₃ : min (joinedExponents n x' (listIndex h' q))
        (joinedExponents n (x' + entryVector h' q (-L)) (listIndex h' q)) =
        if h' = .output then n - 1 - x' h' q else x' h' q - L := by
      rw [joinedExponents_listIndex, joinedExponents_listIndex, Pi.add_apply, Pi.add_apply,
        entryVector_apply]
      simp only [and_self, ite_true]
      split_ifs <;> omega
    rw [listIndex_fst, moveExponent_joinedExponents, h₃, hRect hn fun q' ↦ ?_]
    · simp only [A]; ring
    · have := hx₁ q'
      simp only [Pi.add_apply, entryVector_apply]
      split_ifs <;> omega
  · have h₃ : min (joinedExponents n x' (fixedIndex q))
        (moveExponent (joinedExponents n x') (fixedIndex q) (-L) (fixedIndex q)) = q.rev := by
      rw [moveExponent_self, joinedExponents_fixedIndex]
      simp only [fixedIndex, roleSign]
      omega
    rw [h₃, show (fixedIndex q).1 = .output from rfl,
      hz _ (Int.natCast_nonneg _) (by exact_mod_cast q.rev.isLt)]
    simp only [A]
    ring

end Exponents

namespace EntryLists

/-- The number `M` is so large that the changed entries are close to multiples of `M ^ 2`, and all
rows that occur are less than `N`. -/
structure IsLarge (D : EntryLists d) (l M N : ℕ) : Prop where
  sq : (M : ℤ) ^ 2 = 4 * (M ^ 2 / 4 : ℕ)
  pos : 0 < M ^ 2 / 4
  small : ∀ h p, |M * D.shift h (D.entry h p)| + d + 3 ≤ (M ^ 2 / 4 : ℕ)
  lower : ∀ h p, l + 1 < D.entry h p
  upper : ∀ h p, D.entry h p + l + 1 < D.n
  le : D.n ≤ N
  width : 2 * d ≤ D.bigN M

/-- The first one of the last `l + 1` rows of the columns of a group. -/
def startRow (D : EntryLists d) (l : ℕ) (α : Role × ℤ) : ℤ :=
  (if α.1 = .output then D.n - α.2 else α.2) - l - 1

/-- The value of a vector that occurs if an element of the group is raised by the stretched leg
plus one. -/
def raisedValue (D : EntryLists d) (l : ℕ) (v : Role × Fin N → ℂ) (α : Role × ℤ) : ℂ :=
  extendRow v α.1 (D.startRow l α + if α.1 = .output then 0 else (l + 1 : ℤ))

/-- The value of a vector that occurs if an element of the group is lowered by the stretched
leg. -/
def loweredValue (D : EntryLists d) (l : ℕ) (v : Role × Fin N → ℂ) (α : Role × ℤ) : ℂ :=
  extendRow v α.1 (D.startRow l α + if α.1 = .output then (l + 1 : ℤ) else 0)

/-- The sum over all pairs of groups. -/
def pairSum (D : EntryLists d) (l M : ℕ) (v w : Role × Fin N → ℂ) : ℂ :=
  ∑ α ∈ D.groups, ∑ β ∈ D.groups, roleSign α.1 * roleSign β.1 * D.raisedValue l v α *
    (D.loweredValue l w β - extendRow w .output 0) * D.movedCoefficient l M α β

/-- The other terms for one element of a group. -/
def elementTerm (D : EntryLists d) (l : ℕ) (v w : Role × Fin N → ℂ) (α : Role × ℤ) : ℂ :=
  D.raisedValue l v α * (D.raisedValue l w α - D.loweredValue l w α) +
    roleSign α.1 * ∑ j ∈ range (l + 1), nextValue v α.1 (D.startRow l α + j) *
      rowDrop w α.1 (D.startRow l α + j)

variable {D : EntryLists d} {l M : ℕ} {S : DiagramTriple}

private theorem stretchedLeg_cast (l M : ℕ) : (stretchedLeg l M : ℤ) = bigL l M := by
  rw [stretchedLeg, bigL]; push_cast; rfl

private theorem rowLen_eq_card {Y : YoungDiagram} (hd : Y.rowLen 0 ≤ d) (i : ℕ) :
    Y.rowLen i = #{p : Fin d | i < Y.colLen p} := by
  have h (p : Fin d) : i < Y.colLen p ↔ p.val < Y.rowLen i := by
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
  simp only [h, Fin.card_filter_val_lt]
  exact (min_eq_right ((Y.rowLen_anti 0 i (Nat.zero_le _)).trans hd)).symm

/-- The lengths of the rows of the changed triple. -/
private theorem rowLen_changedTriple (hS : D.IsChangedTriple M S) (r : Role) (k : ℕ) :
    ((S.diagram r).rowLen k : ℤ) = ∑ p, if k < (if r = .output then D.bigN M - D.changed M r p else
      D.changed M r p) then 1 else 0 := by
  have key {Y : YoungDiagram} (hd : Y.rowLen 0 ≤ d) (c : Fin d → ℤ)
      (hc : ∀ p : Fin d, (Y.colLen p : ℤ) = c p) :
      (Y.rowLen k : ℤ) = ∑ p, if k < c p then 1 else 0 := by
    rw [rowLen_eq_card hd, card_filter]
    push_cast
    exact sum_congr rfl fun p _ ↦ if_congr (by rw [← hc]; exact Nat.cast_lt.symm) rfl rfl
  cases r
  · exact key hS.left_width _ hS.left
  · exact key hS.right_width _ hS.right
  · refine (key hS.output_width _ hS.output).trans ?_
    exact Equiv.sum_comp Fin.revPerm fun p ↦
      if (k : ℤ) < D.bigN M - D.changed M .output p then (1 : ℤ) else 0

private theorem sum_range_indicator (X : ℤ → ℂ) {a : ℤ} {m : ℕ} (ha : 0 ≤ a) (hm : a + m ≤ N) :
    ∑ i ∈ range N, X i * ((if a ≤ i ∧ i < a + m then 1 else 0 : ℤ) : ℂ) =
      ∑ j ∈ range m, X (a + j) := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le ha
  have h : Ico a (a + m) = {i ∈ range N | (a : ℤ) ≤ (i : ℕ) ∧ ((i : ℕ) : ℤ) < a + m} := by
    ext i; simp only [mem_Ico, mem_filter, mem_range]; omega
  have h₁ := sum_Ico_eq_sum_range (fun i : ℕ ↦ X i) a (a + m)
  rw [Nat.add_sub_cancel_left, h, sum_filter] at h₁
  simp only [Nat.cast_add] at h₁
  rw [← h₁]
  exact sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- A sum over the entries as a sum over the groups. -/
private theorem sum_groups (D : EntryLists d) (F : Role × ℤ → ℂ) (X : Role → Fin d → ℂ) :
    ∑ h, ∑ p, F (h, D.entry h p) * X h p =
      ∑ α ∈ D.groups, F α * ∑ p with D.entry α.1 p = α.2, X α.1 p := by
  rw [← sum_product' (f := fun h p ↦ F (h, D.entry h p) * X h p), univ_product_univ,
    ← sum_fiberwise_of_maps_to (t := D.groups) (g := fun q ↦ (q.1, D.entry q.1 q.2))
      fun q _ ↦ mem_image_of_mem _ (mem_univ q)]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [mul_sum]
  refine sum_nbij' (fun q ↦ q.2) (fun p ↦ (α.1, p)) ?_ ?_ ?_ (fun p _ ↦ rfl) ?_
  · rintro ⟨h, p⟩ hq
    obtain rfl := (mem_filter.mp hq).2
    simp
  · intro p hp
    simpa [Prod.ext_iff] using hp
  all_goals
    rintro ⟨h, p⟩ hq
    obtain rfl := (mem_filter.mp hq).2
    rfl

namespace IsLarge

variable (hD : D.IsLarge l M N)
include hD

private theorem leg_eq : (stretchedLeg l M : ℤ) = M ^ 2 * l + 2 * (M ^ 2 / 4 : ℕ) := by
  rw [stretchedLeg_cast, bigL, hD.sq]
  omega

/-- A changed entry is close to a multiple of `M ^ 2`. -/
theorem changed_bounds (h : Role) (p : Fin d) :
    M ^ 2 * D.entry h p + d + 3 ≤ D.changed M h p + (M ^ 2 / 4 : ℕ) ∧
      D.changed M h p + d + 3 ≤ M ^ 2 * D.entry h p + (M ^ 2 / 4 : ℕ) := by
  have h₁ := hD.small h p
  have h₂ := abs_le.mp (le_refl |M * D.shift h (D.entry h p)|)
  rw [changed]
  omega

private theorem element_bounds (h : Role) (p : Fin d) :
    M ^ 2 * D.entry h p + 2 ≤ D.element M h p + (M ^ 2 / 4 : ℕ) ∧
      D.element M h p + 2 ≤ M ^ 2 * D.entry h p + (M ^ 2 / 4 : ℕ) := by
  have h₁ := hD.changed_bounds h p
  have h₂ : #{q | q < p ∧ D.entry h q = D.entry h p} ≤ d :=
    (card_le_univ _).trans_eq (Fintype.card_fin d)
  rw [element]
  omega

private theorem startRow_bounds (h : Role) (p : Fin d) :
    0 < D.startRow l (h, D.entry h p) ∧ D.startRow l (h, D.entry h p) + l + 1 < N := by
  have h₁ := hD.lower h p
  have h₂ := hD.upper h p
  have h₃ := hD.le
  simp only [startRow]
  split_ifs <;> omega

omit hD in
private theorem mul_startRow (l M : ℕ) (h : Role) (p : Fin d) :
    (M : ℤ) ^ 2 * D.startRow l (h, D.entry h p) + M ^ 2 * l + M ^ 2 =
      if h = .output then D.bigN M - M ^ 2 * D.entry h p else M ^ 2 * D.entry h p := by
  simp only [startRow, bigN]
  split_ifs <;> ring

/-- The value of the test vector at the smaller exponent if an element is raised. -/
private theorem extendRow_testRows_element (v : Role × Fin N → ℂ) (h : Role) (p : Fin d) :
    extendRow (testRows M N v) h (if h = .output then
      D.bigN M - 1 - D.element M h p - (stretchedLeg l M + 1) else D.element M h p) =
      -D.raisedValue l v (h, D.entry h p) := by
  have h₁ := hD.element_bounds h p
  have h₂ := hD.startRow_bounds h p
  have h₃ := hD.leg_eq
  have h₄ := hD.sq
  have h₅ := hD.pos
  have h₆ := mul_startRow (D := D) l M h p
  rw [raisedValue]
  set k := D.startRow l (h, D.entry h p)
  have h₇ : (M : ℤ) ^ 2 * (k + l + 1 + 1) ≤ M ^ 2 * N :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have h₈ : (M : ℤ) ^ 2 * (k + l) = M ^ 2 * k + M ^ 2 * l := mul_add ..
  have h₉ : (0 : ℤ) ≤ M ^ 2 * l := by positivity
  rw [mul_add_one, mul_add_one, h₈] at h₇
  by_cases hh : h = .output
  · simp only [hh, ite_true] at h₁ h₆ ⊢
    rw [extendRow_testRows (k := k) v _ h₂.1.le (by omega) (by omega) (by omega), nextValue,
      ite_eq_left rfl, add_zero]
  · simp only [hh, ite_false] at h₆ ⊢
    rw [extendRow_testRows (k := k + l) v _ (by omega) (by omega) (by omega) (by omega),
      nextValue, ite_eq_right hh, add_assoc]

/-- The value of the stretched vector at the smaller exponent if an element is lowered. -/
private theorem extendRow_stretchRows_element (w : Role × Fin N → ℂ) (h : Role) (p : Fin d) :
    extendRow (stretchRows M N w) h (if h = .output then D.bigN M - 1 - D.element M h p else
      D.element M h p - stretchedLeg l M) = D.loweredValue l w (h, D.entry h p) := by
  have h₁ := hD.element_bounds h p
  have h₂ := hD.startRow_bounds h p
  have h₃ := hD.leg_eq
  have h₄ := hD.sq
  have h₅ := hD.pos
  have h₆ := mul_startRow (D := D) l M h p
  rw [loweredValue]
  set k := D.startRow l (h, D.entry h p)
  have h₇ : (M : ℤ) ^ 2 * 1 ≤ M ^ 2 * k := mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have h₈ : (M : ℤ) ^ 2 * (k + (l + 1)) = M ^ 2 * k + M ^ 2 * l + M ^ 2 := by ring
  have h₉ : (0 : ℤ) ≤ M ^ 2 * l := by positivity
  by_cases hh : h = .output
  · simp only [hh, ite_true] at h₁ h₆ ⊢
    exact extendRow_stretchRows w _ (by omega) (by omega) (by omega)
  · simp only [hh, ite_false, add_zero] at h₆ ⊢
    exact extendRow_stretchRows w _ (by omega) (by omega) (by omega)

/-- The value of the stretched vector if the element was raised before. -/
private theorem extendRow_stretchRows_raised (w : Role × Fin N → ℂ) (h : Role) (p : Fin d) :
    extendRow (stretchRows M N w) h (if h = .output then
      D.bigN M - 1 - (D.element M h p + (stretchedLeg l M + 1)) else
        D.element M h p + (stretchedLeg l M + 1) - stretchedLeg l M) =
      D.raisedValue l w (h, D.entry h p) := by
  have h₁ := hD.element_bounds h p
  have h₂ := hD.startRow_bounds h p
  have h₃ := hD.leg_eq
  have h₄ := hD.sq
  have h₅ := hD.pos
  have h₆ := mul_startRow (D := D) l M h p
  rw [raisedValue]
  set k := D.startRow l (h, D.entry h p)
  have h₇ : (M : ℤ) ^ 2 * 1 ≤ M ^ 2 * k := mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have h₈ : (M : ℤ) ^ 2 * (k + (l + 1)) = M ^ 2 * k + M ^ 2 * l + M ^ 2 := by ring
  have h₉ : (0 : ℤ) ≤ M ^ 2 * l := by positivity
  by_cases hh : h = .output
  · simp only [hh, ite_true, add_zero] at h₁ h₆ ⊢
    exact extendRow_stretchRows w _ (by omega) (by omega) (by omega)
  · simp only [hh, ite_false] at h₆ ⊢
    exact extendRow_stretchRows w _ (by omega) (by omega) (by omega)

/-- The number of columns of the changed triple that end in the `L + 1` rows below a row where the
stretched vector changes its value. -/
private theorem rowLen_sub_changedTriple (hS : D.IsChangedTriple M S) (r : Role) (i : ℕ) :
    ((S.diagram r).rowLen (M ^ 2 * i + (3 * (M ^ 2 / 4) - 1)) -
      (S.diagram r).rowLen (M ^ 2 * i + (3 * (M ^ 2 / 4) - 1) + stretchedLeg l M + 1) : ℤ) =
      ∑ p, if D.startRow l (r, D.entry r p) ≤ i ∧ i < D.startRow l (r, D.entry r p) + (l + 1)
        then 1 else 0 := by
  rw [rowLen_changedTriple hS, rowLen_changedTriple hS, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  have h₁ := hD.changed_bounds r p
  have h₂ := mul_startRow (D := D) l M r p
  have h₃ := hD.leg_eq
  have h₄ := hD.sq
  have h₅ := hD.pos
  set k := D.startRow l (r, D.entry r p)
  obtain ⟨c, hc, hc₁, hc₂⟩ : ∃ c : ℤ, (if r = .output then D.bigN M - D.changed M r p else
      D.changed M r p) = c ∧ M ^ 2 * k + M ^ 2 * l + M ^ 2 + 3 ≤ c + (M ^ 2 / 4 : ℕ) ∧
      c + 3 ≤ M ^ 2 * k + M ^ 2 * l + M ^ 2 + (M ^ 2 / 4 : ℕ) := by
    refine ⟨_, rfl, ?_⟩
    rw [h₂]
    split_ifs <;> omega
  have h₆ : ((M ^ 2 * i + (3 * (M ^ 2 / 4) - 1) : ℕ) : ℤ) =
      M ^ 2 * i + 3 * (M ^ 2 / 4 : ℕ) - 1 := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  rw [hc, Nat.cast_add _ 1, Nat.cast_add _ (stretchedLeg l M), h₆, h₃]
  have key (a b : ℤ) (h : a + 1 ≤ b) : (M : ℤ) ^ 2 * a + M ^ 2 ≤ M ^ 2 * b := by
    rw [← mul_add_one]; exact mul_le_mul_of_nonneg_left h (by positivity)
  have h₇ : i < k + (l + 1) ↔ (M : ℤ) ^ 2 * i + 3 * (M ^ 2 / 4 : ℕ) - 1 < c := by
    constructor <;> intro h
    · have := key i (k + l + 1) (by omega)
      rw [mul_add_one, mul_add] at this
      omega
    · by_contra h'
      have := key (k + l) i (by omega)
      rw [mul_add] at this
      omega
  have h₈ : k ≤ i ↔ ¬ (M : ℤ) ^ 2 * i + 3 * (M ^ 2 / 4 : ℕ) - 1 +
      (M ^ 2 * l + 2 * (M ^ 2 / 4 : ℕ)) + (1 : ℕ) < c := by
    constructor <;> intro h
    · have : (M : ℤ) ^ 2 * k ≤ M ^ 2 * i := mul_le_mul_of_nonneg_left h (by positivity)
      omega
    · by_contra h'
      have := key i k (by omega)
      omega
  have h₉ : (0 : ℤ) ≤ M ^ 2 * l := by positivity
  split_ifs <;> omega

/-- The differences of the values of the stretched vector. -/
private theorem rowDrop_stretchRows (w : Role × Fin N → ℂ) (r : Role) (i : ℕ) {y : ℕ}
    (hy : y < M ^ 2) : rowDrop (stretchRows M N w) r (M ^ 2 * i + y : ℕ) =
      if y = 3 * (M ^ 2 / 4) - 1 then rowDrop w r i else 0 := by
  have h₁ := hD.sq
  have h₂ := hD.pos
  have h₃ : (M : ℤ) ^ 2 * (i + 1) = M ^ 2 * i + M ^ 2 := by ring
  have h₄ : (0 : ℤ) ≤ M ^ 2 * i := by positivity
  have key (y : ℕ) (hy : y ≤ M ^ 2) : extendRow (stretchRows M N w) r (M ^ 2 * i + y) =
      if y < 3 * (M ^ 2 / 4) then extendRow w r i else extendRow w r (i + 1) := by
    have hy : (y : ℤ) ≤ M ^ 2 := by exact_mod_cast hy
    split_ifs with h <;> exact extendRow_stretchRows w r (by omega) (by omega) (by omega)
  have h₅ := key y hy.le
  have h₆ := key (y + 1) hy
  push_cast at h₆ ⊢
  rw [rowDrop, rowDrop, add_assoc, h₅, h₆]
  split_ifs <;> first | omega | simp

/-- The first sum in the bracket of the operator. -/
private theorem sum_rowLen_stretchRows (hS : D.IsChangedTriple M S) (v w : Role × Fin N → ℂ) :
    ∑ p : Role × Fin (M ^ 2 * N), roleSign p.1 * ((S.diagram p.1).rowLen p.2 -
      (S.diagram p.1).rowLen (p.2 + stretchedLeg l M + 1) : ℤ) *
        rowDrop (stretchRows M N w) p.1 (p.2 : ℕ) * testRows M N v p =
      -∑ h, ∑ p, roleSign h * ∑ j ∈ range (l + 1),
        nextValue v h (D.startRow l (h, D.entry h p) + j) *
          rowDrop w h (D.startRow l (h, D.entry h p) + j) := by
  have h₁ := hD.sq
  have h₂ := hD.pos
  have h₃ : M ^ 2 = 4 * (M ^ 2 / 4) := by exact_mod_cast h₁
  rw [Fintype.sum_prod_type, ← sum_neg_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  let X (k : ℕ) : ℂ := roleSign r * ((S.diagram r).rowLen k -
    (S.diagram r).rowLen (k + stretchedLeg l M + 1) : ℤ) *
      rowDrop (stretchRows M N w) r k * extendRow (testRows M N v) r k
  have h₄ (k : Fin (M ^ 2 * N)) : roleSign r * ((S.diagram r).rowLen k -
      (S.diagram r).rowLen (k + stretchedLeg l M + 1) : ℤ) *
        rowDrop (stretchRows M N w) r (k : ℕ) * testRows M N v (r, k) = X k := by
    simp only [X, extendRow_val]
  have h₅ (i : ℕ) (hi : i ∈ range N) : ∑ y ∈ range (M ^ 2), X (M ^ 2 * i + y) =
      -∑ p, roleSign r * nextValue v r i * rowDrop w r i *
        ((if D.startRow l (r, D.entry r p) ≤ i ∧ i < D.startRow l (r, D.entry r p) + (l + 1 : ℕ)
          then 1 else 0 : ℤ) : ℂ) := by
    rw [sum_eq_single (3 * (M ^ 2 / 4) - 1) (fun y hy hne ↦ ?_) fun h ↦ ?_]
    · have h₆ : ((M ^ 2 * i + (3 * (M ^ 2 / 4) - 1) : ℕ) : ℤ) =
          M ^ 2 * i + 3 * (M ^ 2 / 4 : ℕ) - 1 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
      have h₇ : (M : ℤ) ^ 2 * (i + 1) ≤ M ^ 2 * N :=
        mul_le_mul_of_nonneg_left (by have := mem_range.mp hi; omega) (by positivity)
      rw [mul_add_one] at h₇
      simp only [X]
      rw [hD.rowLen_sub_changedTriple hS, hD.rowDrop_stretchRows w r i (by omega),
        ite_eq_left rfl, h₆, extendRow_testRows (k := i) v r (by omega) (by omega) (by omega)
          (by omega), ← mul_sum]
      push_cast
      ring
    · simp only [X]
      rw [hD.rowDrop_stretchRows w r i (mem_range.mp hy), ite_eq_right hne, mul_zero, zero_mul]
    · exact absurd (mem_range.mpr (by omega)) h
  simp only [h₄]
  rw [Fin.sum_univ_eq_sum_range X, sum_range_blocks, sum_congr rfl h₅, sum_neg_distrib, sum_comm]
  refine congrArg _ (sum_congr rfl fun p _ ↦ ?_)
  have h₈ := hD.startRow_bounds r p
  rw [mul_sum, sum_range_indicator (fun i ↦ roleSign r * nextValue v r i * rowDrop w r i)
    h₈.1.le (by push_cast; omega)]
  exact sum_congr rfl fun j _ ↦ mul_assoc _ _ _

/-- The second derivative at the stretched vector and the test vector. -/
private theorem mixedValue_stretchRows
    (hRect : ∀ {n : ℤ}, 2 * d ≤ n → ∀ {x : Role → Fin d → ℤ},
      (∀ p, 0 ≤ x .output p ∧ x .output p ≤ n - 1 - d) →
        splitValue (joinedExponents n x) = rectangleCoefficient n x)
    (hPower : ∀ {τ : SplitIndex d → ℤ}, (∀ p, 0 ≤ τ ⟨.output, p⟩) → ∀ L : ℕ,
      ∑ q, roleSign q.1 * splitValue (moveExponent τ q (-L)) = 0)
    (hRaised : ∀ α, D.raisedCoefficient M α = D.mult α) (v w : Role × Fin N → ℂ) :
    mixedValue (stretchedLeg l M) (joinedExponents (D.bigN M) (D.element M)) (stretchRows M N w)
      (testRows M N v) = -D.pairSum l M v w - ∑ h, ∑ p, D.raisedValue l v (h, D.entry h p) *
        (D.raisedValue l w (h, D.entry h p) - D.loweredValue l w (h, D.entry h p)) := by
  have h₁ := hD.sq
  have h₂ := hD.leg_eq
  have h₃ : (0 : ℤ) ≤ M ^ 2 * l := by positivity
  have h₄ (p : Fin d) : (d : ℤ) + 3 ≤ (M ^ 2 / 4 : ℕ) := by
    have := hD.small .left p
    have := abs_nonneg (M * D.shift .left (D.entry .left p))
    omega
  have hd : d ≤ stretchedLeg l M := by
    rcases Nat.eq_zero_or_pos d with h | h
    · omega
    · have := h₄ ⟨0, h⟩
      omega
  rw [mixedValue_joinedExponents hRect hPower hD.width hd (u := extendRow w .output 0)
    (fun p ↦ ?_) fun i hi hi' ↦ ?_]
  rotate_left
  · have h₅ := hD.element_bounds .output p
    have h₆ := h₄ p
    have h₇ : (M : ℤ) ^ 2 * (l + 2) ≤ M ^ 2 * D.entry .output p :=
      mul_le_mul_of_nonneg_left (by have := hD.lower .output p; omega) (by positivity)
    have h₈ : (M : ℤ) ^ 2 * (D.entry .output p + l + 2) ≤ D.bigN M :=
      mul_le_mul_of_nonneg_left (by have := hD.upper .output p; omega) (by positivity)
    rw [mul_add] at h₇
    rw [mul_add, mul_add] at h₈
    omega
  · have := h₄ ⟨0, by omega⟩
    exact extendRow_stretchRows w _ hi (by omega) (by omega)
  let c (h : Role) (p : Fin d) (h' : Role) (q : Fin d) : ℂ := (rectangleCoefficient (D.bigN M)
    (D.element M + entryVector h p (stretchedLeg l M + 1) +
      entryVector h' q (-stretchedLeg l M)) : ℚ)
  let F (α : Role × ℤ) : ℂ := roleSign α.1 * D.raisedValue l v α
  let G (β : Role × ℤ) : ℂ := roleSign β.1 * (D.loweredValue l w β - extendRow w .output 0)
  let H (α : Role × ℤ) : ℂ := D.raisedValue l v α * (D.raisedValue l w α - D.loweredValue l w α)
  have hz (h : Role) (p : Fin d) (h' : Role) (q : Fin d) : extendRow (stretchRows M N w) h'
      (if h' = .output then
        D.bigN M - 1 - (D.element M + entryVector h p (stretchedLeg l M + 1)) h' q else
        (D.element M + entryVector h p (stretchedLeg l M + 1)) h' q - stretchedLeg l M) =
      if h' = h ∧ q = p then D.raisedValue l w (h, D.entry h p) else
        D.loweredValue l w (h', D.entry h' q) := by
    simp only [Pi.add_apply, entryVector_apply]
    by_cases h₅ : h' = h ∧ q = p
    · obtain ⟨rfl, rfl⟩ := h₅
      simp only [and_self, ite_true]
      exact hD.extendRow_stretchRows_raised w h' q
    · simp only [h₅, ite_false, add_zero]
      exact hD.extendRow_stretchRows_element w h' q
  have hpq (h : Role) (p : Fin d) (h' : Role) (q : Fin d) : roleSign h * roleSign h' *
      extendRow (testRows M N v) h (if h = .output then
        D.bigN M - 1 - D.element M h p - (stretchedLeg l M + 1) else D.element M h p) *
      (extendRow (stretchRows M N w) h' (if h' = .output then
        D.bigN M - 1 - (D.element M + entryVector h p (stretchedLeg l M + 1)) h' q else
        (D.element M + entryVector h p (stretchedLeg l M + 1)) h' q - stretchedLeg l M) -
          extendRow w .output 0) * c h p h' q =
      -(F (h, D.entry h p) * (G (h', D.entry h' q) * c h p h' q)) -
        if h' = h ∧ q = p then H (h, D.entry h p) * c h p h p else 0 := by
    rw [hz, hD.extendRow_testRows_element]
    by_cases h₅ : h' = h ∧ q = p
    · obtain ⟨rfl, rfl⟩ := h₅
      have hσ : (roleSign h' : ℂ) * roleSign h' = 1 := by cases h' <;> simp [roleSign]
      simp only [and_self, ite_true, F, G, H]
      linear_combination -(H (h', D.entry h' q) * c h' q h' q) * hσ
    · simp only [h₅, ite_false, F, G]
      ring
  have hdiag (h : Role) (p : Fin d) : c h p h p =
      (rectangleCoefficient (D.bigN M) (D.element M + entryVector h p 1) : ℚ) := by
    refine congrArg (fun x ↦ ((rectangleCoefficient (D.bigN M) x : ℚ) : ℂ)) ?_
    ext h' q
    simp only [Pi.add_apply, entryVector_apply]
    split_ifs <;> ring
  have hsum (h : Role) (p : Fin d) : ∑ h', ∑ q,
      (if h' = h ∧ q = p then H (h, D.entry h p) * c h p h p else 0) =
        H (h, D.entry h p) * c h p h p := by
    rw [sum_eq_single h (fun h' _ hne ↦ by simp [hne]) (by simp)]
    simp
  refine (sum_congr rfl fun h _ ↦ sum_congr rfl fun p _ ↦ sum_congr rfl fun h' _ ↦
    sum_congr rfl fun q _ ↦ hpq h p h' q).trans ?_
  simp only [sum_sub_distrib, sum_neg_distrib, hsum]
  congr 1
  · simp only [← mul_sum, sum_groups D G]
    rw [sum_groups D F, pairSum]
    refine congrArg _ (sum_congr rfl fun α _ ↦ ?_)
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun β _ ↦ ?_
    rw [← mul_sum, movedCoefficient, ← stretchedLeg_cast]
    push_cast
    simp only [F, G, c]
    ring
  · have h₆ := sum_groups D H fun _ _ ↦ 1
    simp only [mul_one] at h₆
    change _ = ∑ h, ∑ p, H (h, D.entry h p)
    simp only [h₆, hdiag]
    rw [sum_groups D H]
    refine sum_congr rfl fun α _ ↦ ?_
    have h₇ := congrArg (Rat.cast : ℚ → ℂ) (hRaised α)
    rw [raisedCoefficient, mult] at h₇
    push_cast at h₇
    rw [h₇, sum_const, nsmul_one]

/-- The form `E` of a vector and the image of a vector `w` under the operator, provided that the
three first values of this image are equal. The hypotheses `hRect` and `hPower` are statements
about the coefficients of a splitting of the variables. -/
theorem rowForm_rawOperator
    (hRect : ∀ {n : ℤ}, 2 * d ≤ n → ∀ {x : Role → Fin d → ℤ},
      (∀ p, 0 ≤ x .output p ∧ x .output p ≤ n - 1 - d) →
        splitValue (joinedExponents n x) = rectangleCoefficient n x)
    (hPower : ∀ {τ : SplitIndex d → ℤ}, (∀ p, 0 ≤ τ ⟨.output, p⟩) → ∀ L : ℕ,
      ∑ q, roleSign q.1 * splitValue (moveExponent τ q (-L)) = 0)
    (hRaised : ∀ α, D.raisedCoefficient M α = D.mult α) (hS : D.IsChangedTriple M S)
    (v w : Role × Fin N → ℂ)
    (hw : ∀ (i : Fin N) r r', i.val = 0 →
      sampleRows M N (rawOperator S (stretchedLeg l M) (joinedExponents (D.bigN M) (D.element M))
        (stretchRows M N w)) (r, i) =
      sampleRows M N (rawOperator S (stretchedLeg l M) (joinedExponents (D.bigN M) (D.element M))
        (stretchRows M N w)) (r', i)) :
    rowForm rowPosition ℂ v (sampleRows M N (rawOperator S (stretchedLeg l M)
      (joinedExponents (D.bigN M) (D.element M)) (stretchRows M N w))) =
      -D.pairSum l M v w - ∑ h, ∑ p, D.elementTerm l v w (h, D.entry h p) := by
  rw [rowForm_sampleRows M v _ hw, rowBracket_operator, hD.sum_rowLen_stretchRows hS,
    hD.mixedValue_stretchRows hRect hPower hRaised]
  simp only [elementTerm, sum_add_distrib]
  ring

end IsLarge

end EntryLists

end QtSelection.ContentRule
