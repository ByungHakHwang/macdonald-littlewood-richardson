import QtSelection.ContentRule.SchurResidueCoefficient
import QtSelection.LR.Horn.IndexSets.Schur
import QtSelection.Macdonald.Duality.LRConjugation

/-!
# Coefficients of Schur polynomials near a multiplicity-one triple

Three lists of `d` integers are divided into groups of equal entries. For a large even integer `M`
we replace an entry `i` by `s = M² i + M a`, where `a` depends on the group, and a group with `m`
entries by the elements `s - m, …, s - 1`. The coefficient of the rectangle with `d` rows of length
`N - 2d` in the product of the three Schur polynomials is considered when elements of the three sets
are changed.

If the changed lists have the Littlewood–Richardson coefficient one, then raising one element of a
group by one gives coefficients whose sum is the size of the group. The sums of the coefficients
obtained by raising an element of a group by `L + 1` and lowering an element of a group by `L` agree
with those for the lists of the complements, where the two groups are exchanged.
-/

noncomputable section

namespace QtSelection.ContentRule

open Finset Equiv MvPolynomial TauCeti Filter SchurResidue

variable {d : ℕ}

/-- The coefficient of the Schur polynomial of the rectangle with `d` rows of length `N - 2d` in
the product of the three Schur polynomials with the exponents `x`. -/
def rectangleCoefficient (N : ℤ) (x : Role → Fin d → ℤ) : ℚ :=
  schurCoefficient d (rectangle d (N - 2 * d).toNat) (∏ h, exponentSchur (x h))

/-- Three lists of `d` integers with an integer `n`. The equal entries `i` of the list `h` form a
group, and `shift h i` is the integer by which this group is separated from the others. -/
structure EntryLists (d : ℕ) where
  n : ℤ
  entry : Role → Fin d → ℤ
  shift : Role → ℤ → ℤ

namespace EntryLists

variable (D : EntryLists d) (l M : ℕ)

/-- The number of entries in the group `α`, which is given by a list and a value. -/
def mult (α : Role × ℤ) : ℕ := #{p | D.entry α.1 p = α.2}

/-- The groups of the three lists. -/
def groups : Finset (Role × ℤ) := univ.image fun q : Role × Fin d ↦ (q.1, D.entry q.1 q.2)

/-- The number `N = M² n`. -/
def bigN : ℤ := M ^ 2 * D.n

/-- The number `L = M² (l + 1/2)` for even `M`. -/
def bigL : ℤ := M ^ 2 * l + M ^ 2 / 2

/-- The changed entries `M² i + M a`. -/
def changed (h : Role) (p : Fin d) : ℤ :=
  M ^ 2 * D.entry h p + M * D.shift h (D.entry h p)

/-- The elements `s - 1, …, s - m` for the groups with `m` entries and changed entries `s`. -/
def element (h : Role) (p : Fin d) : ℤ :=
  D.changed M h p - 1 - #{q | q < p ∧ D.entry h q = D.entry h p}

/-- The sum of the coefficients obtained by raising one element of the group `α` by one. -/
def raisedCoefficient (α : Role × ℤ) : ℚ :=
  ∑ p with D.entry α.1 p = α.2, rectangleCoefficient (D.bigN M) (D.element M + entryVector α.1 p 1)

/-- The sum of the coefficients obtained by raising an element of the group `α` by `L + 1` and
lowering an element of the group `β` by `L`. -/
def movedCoefficient (α β : Role × ℤ) : ℚ :=
  ∑ p with D.entry α.1 p = α.2, ∑ q with D.entry β.1 q = β.2, rectangleCoefficient (D.bigN M)
    (D.element M + entryVector α.1 p (bigL l M + 1) + entryVector β.1 q (-bigL l M))

/-- The lists of the complements, with the entries `n - i` and `2n` in place of `n`. -/
def dual : EntryLists d where
  n := 2 * D.n
  entry h p := D.n - D.entry h p.rev
  shift h i := -D.shift h (D.n - i)

/-- The group of the complements that corresponds to `α`. -/
def dualGroup (α : Role × ℤ) : Role × ℤ := (α.1, D.n - α.2)

/-- The column lengths of the inputs of `T` are the changed entries of the first two lists, and
those of the output are `N` minus the changed entries of the third list. -/
structure IsChangedTriple (T : DiagramTriple) : Prop where
  left_width : T.left.rowLen 0 ≤ d
  right_width : T.right.rowLen 0 ≤ d
  output_width : T.output.rowLen 0 ≤ d
  left : ∀ p : Fin d, (T.left.colLen p : ℤ) = D.changed M .left p
  right : ∀ p : Fin d, (T.right.colLen p : ℤ) = D.changed M .right p
  output : ∀ p : Fin d, (T.output.colLen p : ℤ) = D.bigN M - D.changed M .output p.rev

end EntryLists

section Counting

/-- The size of the group of `p`. -/
private def groupSize (g : Fin d → ℤ) (p : Fin d) : ℕ := #{q | g q = g p}

private theorem groupSize_eq (g : Fin d → ℤ) (p : Fin d) :
    groupSize g p = #{q | q < p ∧ g q = g p} + 1 + later g p := by
  have h (q) : (if g q = g p then 1 else 0) = (if q < p ∧ g q = g p then 1 else 0) +
      (if q = p then 1 else 0) + if p < q ∧ g q = g p then 1 else 0 := by
    rcases lt_trichotomy q p with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  simp only [groupSize, later, card_filter, h, sum_add_distrib]
  simp

private theorem card_pairs (g : Fin d → ℤ) : #(pairs g) = ∑ p, later g p := by
  rw [pairs, card_filter, ← univ_product_univ, sum_product]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [later, card_filter]
  exact sum_congr rfl fun q _ ↦ if_congr (and_congr_right fun _ ↦ eq_comm) rfl rfl

private theorem sum_groupSize (g : Fin d → ℤ) : ∑ p, groupSize g p = 2 * #(pairs g) + d := by
  have h : ∑ p, #{q | q < p ∧ g q = g p} = ∑ p, later g p := by
    simp only [later, card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦
      if_congr (and_congr_right fun _ ↦ eq_comm) rfl rfl
  simp only [groupSize_eq, sum_add_distrib, h, card_pairs]
  simp
  ring

private theorem two_mul_card_pairs_zero : 2 * #(pairs (0 : Fin d → ℤ)) + d = d * d := by
  rw [← sum_groupSize]
  simp [groupSize]

private theorem groupSize_le (g : Fin d → ℤ) (p : Fin d) : groupSize g p ≤ d := by
  exact (card_le_univ _).trans_eq (Fintype.card_fin d)

private theorem later_rev (g : Fin d → ℤ) (p : Fin d) :
    later g p.rev = #{q : Fin d | q < p ∧ g q.rev = g p.rev} := by
  refine card_equiv Fin.revPerm fun q ↦ ?_
  simp [Fin.rev_lt_iff]

end Counting

section Comparison

private theorem sum_entryVector (h : Role) (p : Fin d) (a : ℤ) (σ : Role → Perm (Fin d))
    (i : Fin d) :
    ∑ h', entryVector h p a h' (σ h' i) = if σ h i = p then a else 0 := by
  rw [sum_eq_single h]
  · simp [entryVector_apply]
  · intro h' _ hne; simp [entryVector_apply, hne]
  · simp

/-- Two sums of constant terms agree if their exponents differ by bounded shifts and the partial
sums of the exponents are large. -/
private theorem compare_altResidue {g s κ κ' : Role → Fin d → ℤ} {A N : ℤ} {α β : Role × ℤ}
    {a b c a' b' c' : ℤ} (hs : ∀ h p q, g h p = g h q → s h p = s h q)
    (hκ : ∀ h p q, g h p = g h q → κ h p = κ h q) (hκ' : ∀ h p q, g h p = g h q → κ' h p = κ' h q)
    (hb : ∀ h p, |κ h p| ≤ d) (hb' : ∀ h p, |κ' h p| ≤ d) (ha : |a| + |b| ≤ 1)
    (ha' : |a'| + |b'| ≤ 1) (hc : |c| ≤ d + 1) (hc' : |c'| ≤ d + 1)
    (hdeg : ∑ h, ∑ p, κ h p + a + b + d * c = ∑ h, ∑ p, κ' h p + a' + b' + d * c')
    (hcard : ∑ h, ∑ p, groupSize (g h) p = d ^ 2 + 2)
    (hbig : ∀ (σ : Role → Perm (Fin d)) p q, ∀ B : Finset (Fin d), B.Nonempty → B ≠ univ →
      (d ^ 2 + 3 + d * (4 * d + 2) : ℤ) < |∑ i ∈ B, ((∑ h, s h (σ h i) - N) +
        ((if σ α.1 i = p then A else 0) - if σ β.1 i = q then A else 0))|) :
    ∑ p with g α.1 p = α.2, ∑ q with g β.1 q = β.2, altResidue (s + κ +
      (fun h p ↦ (later (g h) p : ℤ)) + entryVector α.1 p (A + a) +
        entryVector β.1 q (-A + b)) (c - N) =
    ∑ p with g α.1 p = α.2, ∑ q with g β.1 q = β.2, altResidue (s + κ' +
      (fun h p ↦ (later (g h) p : ℤ)) + entryVector α.1 p (A + a') +
        entryVector β.1 q (-A + b')) (c' - N) := by
  refine sum_altResidue_congr (fun h p q hpq ↦ ?_) (fun h p q hpq ↦ ?_) α β fun p q _ _ σ ↦ ?_
  · exact congrArg₂ (· + ·) (hs h p q hpq) (hκ h p q hpq)
  · exact congrArg₂ (· + ·) (hs h p q hpq) (hκ' h p q hpq)
  let v : Fin d → ℤ := fun i ↦ (∑ h, s h (σ h i) - N) +
    ((if σ α.1 i = p then A else 0) - if σ β.1 i = q then A else 0)
  let u (κ : Role → Fin d → ℤ) (a b c : ℤ) : Fin d → ℤ := fun i ↦ ∑ h, κ h (σ h i) +
    (if σ α.1 i = p then a else 0) + (if σ β.1 i = q then b else 0) + c
  have key (κ : Role → Fin d → ℤ) (a b c : ℤ) :
      ∑ h, (s + κ + entryVector α.1 p (A + a) + entryVector β.1 q (-A + b)) h ∘ σ h +
        (fun _ ↦ c - N) = v + u κ a b c := by
    ext i
    simp only [Pi.add_apply, Finset.sum_apply, Function.comp_apply, sum_add_distrib,
      sum_entryVector, v, u]
    split_ifs <;> ring
  have hu {κ : Role → Fin d → ℤ} {a b c : ℤ} (hb : ∀ h p, |κ h p| ≤ d) (ha : |a| + |b| ≤ 1)
      (hc : |c| ≤ d + 1) (i) : |u κ a b c i| ≤ 4 * d + 2 := by
    have h1 : |∑ h, κ h (σ h i)| ≤ 3 * d := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun h _ ↦ hb h _).trans ?_)
      rw [sum_const, nsmul_eq_mul]
      exact le_of_eq rfl
    have h2 : |if σ α.1 i = p then a else 0| ≤ |a| := by split_ifs <;> simp
    have h3 : |if σ β.1 i = q then b else 0| ≤ |b| := by split_ifs <;> simp
    refine (abs_add_le _ _).trans ?_
    have h4 := abs_add_le (∑ h, κ h (σ h i) + if σ α.1 i = p then a else 0)
      (if σ β.1 i = q then b else 0)
    have h5 := abs_add_le (∑ h, κ h (σ h i)) (if σ α.1 i = p then a else 0)
    omega
  have hsum (κ : Role → Fin d → ℤ) (a b c : ℤ) :
      ∑ i, u κ a b c i = ∑ h, ∑ p, κ h p + a + b + d * c := by
    have h1 : ∑ i, ∑ h, κ h (σ h i) = ∑ h, ∑ p, κ h p := by
      rw [sum_comm]
      exact sum_congr rfl fun h _ ↦ Equiv.sum_comp (σ h) (κ h)
    have h2 (h : Role) (p : Fin d) (a : ℤ) : (∑ i, if σ h i = p then a else 0) = a := by
      rw [Equiv.sum_comp (σ h) fun i ↦ if i = p then a else 0]; simp
    simp only [u, sum_add_distrib, h1, h2]
    simp
  rw [key, key]
  have hN : (∑ h, movedPairs (g h) (σ h)).card = ∑ h, #(pairs (g h)) := by
    rw [Multiset.card_sum]
    exact sum_congr rfl fun h _ ↦ Multiset.card_map _ _
  have h1 : 2 * ∑ h, #(pairs (g h)) + 3 * d = d ^ 2 + 2 := by
    rw [← hcard, mul_sum]
    simp only [sum_groupSize, sum_add_distrib]
    simp only [sum_const, smul_eq_mul]
    rfl
  have h2 := two_mul_card_pairs_zero (d := d)
  rw [← sq] at h2
  refine residue_shift (K := 4 * d + 2) (fun e he ↦ ?_) ?_ (fun B hB hB' ↦ ?_) (hu hb ha hc)
    (hu hb' ha' hc') ?_
  · refine LT.lt.ne ?_
    have : e ∈ pairs 0 := he
    simpa [pairs] using this
  · rw [hN, card_val]
    omega
  · refine lt_of_le_of_lt ?_ (hbig σ p q B hB hB')
    rw [hN, card_val]
    have h3 : ((∑ h, #(pairs (g h)) : ℕ) : ℤ) + #(pairs (0 : Fin d → ℤ)) ≤ d ^ 2 + 1 := by
      exact_mod_cast (by omega : ∑ h, #(pairs (g h)) + #(pairs (0 : Fin d → ℤ)) ≤ d ^ 2 + 1)
    linarith
  · rw [hsum, hsum, hdeg]

end Comparison

section Rectangle

private theorem factorial_mul_rectangleCoefficient {N : ℤ} {x : Role → Fin d → ℤ}
    (hx : ∀ h p, 0 ≤ x h p) (hN : 2 * d ≤ N) :
    (d.factorial : ℚ) * rectangleCoefficient N x = revSign d * altResidue x (d + 1 - N) := by
  rw [rectangleCoefficient, factorial_mul_schurCoefficient hx, Int.toNat_of_nonneg (by omega)]
  congr 2
  ring

/-- For three partitions the coefficient of the rectangle is a Littlewood–Richardson coefficient,
whose output is the complement of the third partition. -/
theorem rectangleCoefficient_betaNumber {N : ℤ} (hN : 2 * d ≤ N) (lam μ ν : YoungDiagram)
    (hlam : lam.colLen 0 ≤ d) (hμ : μ.colLen 0 ≤ d) (hν : ν.rowLen 0 ≤ (N - 2 * d).toNat) :
    rectangleCoefficient (d := d) N (fun
      | .left => fun p ↦ lam.betaNumber d p
      | .right => fun p ↦ μ.betaNumber d p
      | .output => fun p ↦ ν.betaNumber d p) =
    LR.coefficient lam μ (LR.Horn.rectangularComplement d (N - 2 * d).toNat ν) := by
  have hf : (d.factorial : ℚ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
  have hcol : (LR.Horn.rectangularComplement d (N - 2 * d).toNat ν).colLen 0 ≤ d := by
    by_contra! h
    obtain ⟨h, -⟩ := (LR.Horn.mem_rectangularComplement ν).mp
      (YoungDiagram.mem_iff_lt_colLen.mpr h)
    exact lt_irrefl d h
  refine mul_left_cancel₀ hf ?_
  rw [factorial_mul_rectangleCoefficient (fun h p ↦ ?_) hN]
  · refine (factorial_mul_coefficient hlam hμ hcol (fun _ ↦ rfl) (fun _ ↦ rfl) fun p ↦ ?_).symm
    have h1 := (ν.rowLen_anti 0 p.rev (Nat.zero_le _)).trans hν
    have h2 := p.isLt
    rw [LR.Horn.betaNumber_rectangularComplement ν hν, YoungDiagram.betaNumber_def]
    change (ν.betaNumber d p.rev : ℤ) + _ = _
    rw [YoungDiagram.betaNumber_def]
    rw [Fin.val_rev] at h1 ⊢
    omega
  · cases h <;> exact Int.natCast_nonneg _

end Rectangle

namespace EntryLists

section Proof

variable {D : EntryLists d} {l M : ℕ}

private theorem changed_congr {h : Role} {p q : Fin d} (hpq : D.entry h p = D.entry h q) :
    D.changed M h p = D.changed M h q := by rw [changed, changed, hpq]

private theorem element_eq (h : Role) (p : Fin d) :
    D.element M h p = D.changed M h p - groupSize (D.entry h) p + later (D.entry h) p := by
  rw [element, groupSize_eq]
  push_cast
  ring

private theorem two_mul_bigL (hM : Even M) : 2 * bigL l M = (M : ℤ) ^ 2 * (2 * l + 1) := by
  obtain ⟨m, rfl⟩ := hM
  have h : ((m + m : ℕ) : ℤ) ^ 2 = 2 * (2 * m ^ 2) := by push_cast; ring
  rw [bigL, h, Int.mul_ediv_cancel_left _ two_ne_zero]
  ring

/-- The partial sums of the changed entries are far from the multiples of `N`, and also from
their translates by `L`. -/
private theorem eventually_lt_abs (l : ℕ)
    (hsep : ∀ᶠ M : ℕ in atTop, Even M → ∀ k, 0 < k → k < d → ∀ S : Role → Finset (Fin d),
      (∀ h, #(S h) = k) → ∑ h, ∑ p ∈ S h, D.changed M h p ≠ k * D.bigN M) (C : ℤ) :
    ∀ᶠ M : ℕ in atTop, Even M → ∀ k, 0 < k → k < d → ∀ S : Role → Finset (Fin d),
      (∀ h, #(S h) = k) → ∀ e : ℤ, |e| ≤ 1 →
        C < |∑ h, ∑ p ∈ S h, D.changed M h p - k * D.bigN M + e * bigL l M| := by
  let Y (S : Role → Finset (Fin d)) : ℤ := ∑ h, ∑ p ∈ S h, D.shift h (D.entry h p)
  let X (S : Role → Finset (Fin d)) (k : ℕ) : ℤ := ∑ h, ∑ p ∈ S h, D.entry h p - k * D.n
  let Z : ℤ := ∑ h, ∑ p, |D.shift h (D.entry h p)|
  have hY (S) : |Y S| ≤ Z := (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun h _ ↦
    (abs_sum_le_sum_abs _ _).trans <| sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ ↦ abs_nonneg _
  have hXY (M : ℕ) (S) (k : ℕ) : ∑ h, ∑ p ∈ S h, D.changed M h p - k * D.bigN M =
      M ^ 2 * X S k + M * Y S := by
    simp only [changed, bigN, X, Y, sum_add_distrib, ← mul_sum]
    ring
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hsep
  have h0 (S : Role → Finset (Fin d)) (k) (hk : 0 < k) (hk' : k < d) (hS : ∀ h, #(S h) = k) :
      X S k ≠ 0 ∨ Y S ≠ 0 := by
    by_contra! h
    refine hM₀ (2 * M₀) (by omega) (even_two_mul _) k hk hk' S hS (sub_eq_zero.mp ?_)
    rw [hXY, h.1, h.2, mul_zero, mul_zero, add_zero]
  filter_upwards [eventually_ge_atTop (2 * Z + 2 + |C|).toNat] with M hM hM2 k hk hk' S hS e he
  have h1 : 2 * Z + 2 + |C| ≤ M := Int.toNat_le.mp hM
  have hZ : 0 ≤ Z := (abs_nonneg _).trans (hY S)
  have hC := le_abs_self C
  have hC' := abs_nonneg C
  have hL := two_mul_bigL (l := l) hM2
  rw [hXY]
  suffices h : (M : ℤ) ≤ |(M : ℤ) ^ 2 * X S k + M * Y S + e * bigL l M| by omega
  by_cases ht : 2 * X S k + e * (2 * l + 1) = 0
  · have he0 : e = 0 := by
      obtain ⟨h2, h3⟩ := abs_le.mp he
      rcases (by omega : e = -1 ∨ e = 0 ∨ e = 1) with rfl | rfl | rfl <;> omega
    subst he0
    have hX : X S k = 0 := by omega
    have hY0 : Y S ≠ 0 := (h0 S k hk hk' hS).resolve_left (not_not.mpr hX)
    rw [hX, mul_zero, zero_add, zero_mul, add_zero, abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_right (Int.natCast_nonneg M) (Int.one_le_abs hY0)
  · have h2 : 2 * ((M : ℤ) ^ 2 * X S k + M * Y S + e * bigL l M) =
        M * (M * (2 * X S k + e * (2 * l + 1)) + 2 * Y S) := by
      linear_combination e * hL
    have h3 : (2 : ℤ) ≤ |(M : ℤ) * (2 * X S k + e * (2 * l + 1)) + 2 * Y S| := by
      have h4 : (M : ℤ) ≤ |(M : ℤ) * (2 * X S k + e * (2 * l + 1))| := by
        rw [abs_mul, Nat.abs_cast]
        exact le_mul_of_one_le_right (Int.natCast_nonneg M) (Int.one_le_abs ht)
      have h5 := abs_sub_abs_le_abs_sub ((M : ℤ) * (2 * X S k + e * (2 * l + 1))) (-(2 * Y S))
      rw [sub_neg_eq_add, abs_neg, abs_mul 2, abs_two] at h5
      have := hY S
      omega
    have h6 := congrArg abs h2
    rw [abs_mul, abs_mul, abs_two, Nat.abs_cast] at h6
    have h7 := mul_le_mul_of_nonneg_left h3 (Int.natCast_nonneg M)
    omega

/-- All exponents that occur are nonnegative for large `M`. -/
private theorem eventually_bigL_le (hl : ∀ h p, l < D.entry h p) :
    ∀ᶠ M : ℕ in atTop, Even M → ∀ h p, bigL l M ≤ D.element M h p := by
  let Z : ℤ := ∑ h, ∑ p, |D.shift h (D.entry h p)|
  have hZ (h p) : |D.shift h (D.entry h p)| ≤ Z :=
    (single_le_sum (f := fun p ↦ |D.shift h (D.entry h p)|) (fun _ _ ↦ abs_nonneg _)
      (mem_univ p)).trans (single_le_sum (f := fun h ↦ ∑ p, |D.shift h (D.entry h p)|)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ h))
  filter_upwards [eventually_ge_atTop (2 * Z + 2 + d).toNat] with M hM hM2 h p
  have h1 : 2 * Z + 2 + d ≤ M := Int.toNat_le.mp hM
  have h2 := hZ h p
  have h3 := two_mul_bigL (l := l) hM2
  have h4 : (groupSize (D.entry h) p : ℤ) ≤ d := by exact_mod_cast groupSize_le _ p
  have h5 := (abs_le.mp h2).1
  have h0 := (abs_nonneg _).trans h2
  have h6 := hl h p
  rw [element_eq, changed]
  have h7 : (M : ℤ) ^ 2 * (l + 1) ≤ M ^ 2 * D.entry h p :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have h8 : (M : ℤ) * -Z ≤ M * D.shift h (D.entry h p) :=
    mul_le_mul_of_nonneg_left h5 (Int.natCast_nonneg M)
  have h9 : (M : ℤ) * (2 * Z + 2 + d) ≤ M * M := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h10 : 0 ≤ (M : ℤ) * d := by positivity
  linarith

private theorem sum_groupSize_entry (hmult : ∑ α ∈ D.groups, D.mult α ^ 2 = d ^ 2 + 2) :
    ∑ h, ∑ p, groupSize (D.entry h) p = d ^ 2 + 2 := by
  rw [← hmult, ← sum_product', univ_product_univ,
    ← sum_fiberwise_of_maps_to (t := D.groups) (g := fun q ↦ (q.1, D.entry q.1 q.2))
      fun q _ ↦ mem_image_of_mem _ (mem_univ q)]
  refine sum_congr rfl fun α _ ↦ ?_
  have h : ∀ q ∈ ({q | (q.1, D.entry q.1 q.2) = α} : Finset (Role × Fin d)),
      groupSize (D.entry q.1) q.2 = D.mult α := by
    intro q hq
    rw [← (mem_filter.mp hq).2]
    rfl
  rw [sum_congr rfl h, sum_const, smul_eq_mul, sq]
  congr 1
  refine card_nbij' (fun q ↦ q.2) (fun p ↦ (α.1, p)) ?_ ?_ ?_ ?_
  · rintro ⟨h, p⟩ hq
    obtain rfl := (mem_filter.mp hq).2
    simp
  · intro p hp
    simpa [Prod.ext_iff] using hp
  · rintro ⟨h, p⟩ hq
    obtain rfl := (mem_filter.mp hq).2
    rfl
  · intro p _; rfl

private theorem entryVector_zero (h : Role) (p : Fin d) : entryVector h p 0 = 0 := by
  ext h' p'; simp [entryVector_apply]

private theorem nonneg_add_entryVector {x : Role → Fin d → ℤ} {L : ℤ} (hL : 0 ≤ L)
    (hx : ∀ h p, L ≤ x h p) {a b : ℤ} (ha : 0 ≤ a) (hb : -L ≤ b) (h h' : Role) (p p' : Fin d)
    (h'' : Role) (q : Fin d) : 0 ≤ (x + entryVector h p a + entryVector h' p' b) h'' q := by
  have := hx h'' q
  simp only [Pi.add_apply, entryVector_apply]
  split_ifs <;> omega

/-- For large `M` the constant terms of two families of bounded shifts agree. -/
private theorem compare_changed {A : ℤ} (hA : A = 0 ∨ A = bigL l M)
    (hmult : ∑ α ∈ D.groups, D.mult α ^ 2 = d ^ 2 + 2)
    (hlarge : ∀ k, 0 < k → k < d → ∀ S : Role → Finset (Fin d), (∀ h, #(S h) = k) →
      ∀ e : ℤ, |e| ≤ 1 → (d ^ 2 + 3 + d * (4 * d + 2) : ℤ) <
        |∑ h, ∑ p ∈ S h, D.changed M h p - k * D.bigN M + e * bigL l M|)
    {κ κ' : Role → Fin d → ℤ} {α β : Role × ℤ} {a b c a' b' c' : ℤ}
    (hκ : ∀ h p q, D.entry h p = D.entry h q → κ h p = κ h q)
    (hκ' : ∀ h p q, D.entry h p = D.entry h q → κ' h p = κ' h q)
    (hb : ∀ h p, |κ h p| ≤ d) (hb' : ∀ h p, |κ' h p| ≤ d) (ha : |a| + |b| ≤ 1)
    (ha' : |a'| + |b'| ≤ 1) (hc : |c| ≤ d + 1) (hc' : |c'| ≤ d + 1)
    (hdeg : ∑ h, ∑ p, κ h p + a + b + d * c = ∑ h, ∑ p, κ' h p + a' + b' + d * c') :
    ∑ p with D.entry α.1 p = α.2, ∑ q with D.entry β.1 q = β.2, altResidue (D.changed M + κ +
      (fun h p ↦ (later (D.entry h) p : ℤ)) + entryVector α.1 p (A + a) +
      entryVector β.1 q (-A + b)) (c - D.bigN M) =
    ∑ p with D.entry α.1 p = α.2, ∑ q with D.entry β.1 q = β.2, altResidue (D.changed M + κ' +
      (fun h p ↦ (later (D.entry h) p : ℤ)) + entryVector α.1 p (A + a') +
      entryVector β.1 q (-A + b')) (c' - D.bigN M) := by
  refine compare_altResidue (fun h p q ↦ changed_congr) hκ hκ' hb hb' ha ha' hc hc' hdeg
    (sum_groupSize_entry hmult) fun σ p q B hB hB' ↦ ?_
  let e₀ : ℤ := (if (σ α.1)⁻¹ p ∈ B then 1 else 0) - if (σ β.1)⁻¹ q ∈ B then 1 else 0
  have he₀ : |e₀| ≤ 1 := by simp only [e₀]; split_ifs <;> simp
  obtain ⟨e, he, heA⟩ : ∃ e : ℤ, |e| ≤ 1 ∧ e₀ * A = e * bigL l M := by
    rcases hA with rfl | rfl
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨e₀, he₀, rfl⟩
  have h1 := hlarge #B hB.card_pos (by simpa using card_lt_card (ssubset_univ_iff.mpr hB'))
    (fun h ↦ B.map (σ h).toEmbedding) (fun h ↦ card_map _) e he
  refine h1.trans_eq (congrArg abs ?_)
  have h2 (h : Role) (p : Fin d) :
      (∑ i ∈ B, if σ h i = p then A else 0) = (if (σ h)⁻¹ p ∈ B then 1 else 0) * A := by
    simp only [← Perm.eq_inv_iff_eq, sum_ite_eq', ite_mul, one_mul, zero_mul]
  simp only [sum_add_distrib, sum_sub_distrib, h2, sum_map, coe_toEmbedding, sum_const,
    nsmul_eq_mul]
  rw [← heA, sum_comm]
  ring

private theorem element_eq' : D.element M = D.changed M +
    (fun h p ↦ -(groupSize (D.entry h) p : ℤ)) + fun h p ↦ (later (D.entry h) p : ℤ) := by
  ext h p
  rw [element_eq]
  simp [sub_eq_add_neg]

private theorem sum_neg_groupSize (hmult : ∑ α ∈ D.groups, D.mult α ^ 2 = d ^ 2 + 2) :
    ∑ h, ∑ p, -(groupSize (D.entry h) p : ℤ) = -(d ^ 2 + 2) := by
  simp only [sum_neg_distrib]
  rw [neg_inj]
  exact_mod_cast sum_groupSize_entry hmult

private theorem abs_neg_groupSize_le (h : Role) (p : Fin d) :
    |-(groupSize (D.entry h) p : ℤ)| ≤ d := by
  rw [abs_neg, Nat.abs_cast]
  exact_mod_cast groupSize_le _ p

private theorem groupSize_congr {g : Fin d → ℤ} {p q : Fin d} (h : g p = g q) :
    groupSize g p = groupSize g q := by rw [groupSize, groupSize, h]

/-- The multiplicity-one coefficient of the changed triple as a constant term. -/
private theorem factorial_eq_altResidue {T : DiagramTriple} (hT : D.IsChangedTriple M T)
    (hOne : LR.coefficient T.left T.right T.output = 1) :
    (d.factorial : ℚ) =
      revSign d * altResidue (fun h p ↦ D.changed M h p + (d - 1 - p)) (1 - d - D.bigN M) := by
  have h1 := factorial_mul_coefficient (lam := T.left.transpose) (μ := T.right.transpose)
    (ν := T.output.transpose) (d := d) (by simpa using hT.left_width)
    (by simpa using hT.right_width) (by simpa using hT.output_width)
    (x := fun h p ↦ D.changed M h p + (d - 1 - p))
    (c := 1 - d - D.bigN M) (fun p ↦ ?_) (fun p ↦ ?_) fun p ↦ ?_
  · rw [LR.coefficient_transpose, hOne, Nat.cast_one, mul_one] at h1
    exact h1
  all_goals
    have := p.isLt
    rw [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_transpose, Nat.cast_add]
  · rw [hT.left]; omega
  · rw [hT.right]; omega
  · rw [hT.output, Fin.val_rev]; omega

private theorem card_eq_later_zero {g : Fin d → ℤ} (hg : Antitone g) (p : Fin d) :
    #{q | g q < g p} + later g p = later 0 p := by
  rw [later, later, ← card_union_of_disjoint]
  · congr 1
    ext q
    simp only [mem_union, mem_filter, mem_univ, true_and, Pi.zero_apply, and_true]
    constructor
    · rintro (h | h)
      · exact lt_of_not_ge fun h' ↦ (hg h').not_gt h
      · exact h.1
    · intro h
      rcases (hg h.le).lt_or_eq with h' | h'
      · exact .inl h'
      · exact .inr ⟨h, h'⟩
  · rw [disjoint_left]
    intro q hq hq'
    simp only [mem_filter, mem_univ, true_and] at hq hq'
    exact hq.ne hq'.2

/-- Raising one element of a group by one gives the size of the group. -/
private theorem raisedCoefficient_eq (hd : 0 < d) (hanti : ∀ h, Antitone (D.entry h))
    (hmult : ∑ α ∈ D.groups, D.mult α ^ 2 = d ^ 2 + 2)
    (hlarge : ∀ k, 0 < k → k < d → ∀ S : Role → Finset (Fin d), (∀ h, #(S h) = k) →
      ∀ e : ℤ, |e| ≤ 1 → (d ^ 2 + 3 + d * (4 * d + 2) : ℤ) <
        |∑ h, ∑ p ∈ S h, D.changed M h p - k * D.bigN M + e * bigL l M|)
    (hnonneg : ∀ h p, 0 ≤ D.element M h p) (hN : 2 * d ≤ D.bigN M)
    (hOne : ∃ T, D.IsChangedTriple M T ∧ LR.coefficient T.left T.right T.output = 1)
    (α : Role × ℤ) : D.raisedCoefficient M α = D.mult α := by
  obtain ⟨T, hT, hOne⟩ := hOne
  let κ : Role → Fin d → ℤ := fun h p ↦ (#{q | D.entry h q < D.entry h p} : ℤ)
  have hκ (h p) : κ h p + later (D.entry h) p = d - 1 - (p : ℕ) := by
    have h1 := card_eq_later_zero (hanti h) p
    have := p.isLt
    rw [later_zero] at h1
    simp only [κ]
    omega
  have hd2 := two_mul_card_pairs_zero (d := d)
  have hdeg : ∑ h, ∑ p, κ h p + 0 + 0 + (d : ℤ) * (1 - d) = d - 1 := by
    have h1 : ∑ h, ∑ p, (κ h p + later (D.entry h) p) = 3 * #(pairs (0 : Fin d → ℤ)) := by
      have h2 (h) : ∑ p, (κ h p + later (D.entry h) p) = #(pairs (0 : Fin d → ℤ)) := by
        rw [card_pairs, Nat.cast_sum]
        refine sum_congr rfl fun p _ ↦ ?_
        have := p.isLt
        rw [hκ, later_zero]
        omega
      rw [sum_congr rfl fun h _ ↦ h2 h, sum_const, nsmul_eq_mul]
      rfl
    have h3 : 2 * ∑ h, ∑ p, (later (D.entry h) p : ℤ) + 3 * d = d ^ 2 + 2 := by
      have h4 := sum_groupSize_entry hmult
      simp only [sum_groupSize, card_pairs, sum_add_distrib, ← mul_sum] at h4
      simp only [sum_const, smul_eq_mul] at h4
      exact_mod_cast h4
    simp only [sum_add_distrib] at h1
    have h5 : 2 * (#(pairs (0 : Fin d → ℤ)) : ℤ) + d = d * d := by exact_mod_cast hd2
    linarith
  have key := compare_changed (l := l) (α := α) (β := α) (κ := fun h p ↦ -groupSize (D.entry h) p)
    (κ' := κ) (a := 1) (b := 0) (c := d + 1) (a' := 0) (b' := 0) (c' := 1 - d) (.inl rfl) hmult
    hlarge (fun h p q h1 ↦ by rw [groupSize_congr h1]) (fun h p q h1 ↦ by simp only [κ, h1])
    abs_neg_groupSize_le (fun h p ↦ ?_) (by simp) (by simp) (abs_of_nonneg (by positivity)).le
    (by rw [abs_le]; omega) (by rw [sum_neg_groupSize hmult, hdeg]; ring)
  swap
  · rw [Nat.abs_cast]
    exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin d)
  have hbase : (D.changed M + κ + fun h p ↦ (later (D.entry h) p : ℤ)) =
      fun h p ↦ D.changed M h p + (d - 1 - p) := by
    ext h p
    simp only [Pi.add_apply]
    rw [add_assoc, hκ]
  simp only [← element_eq', hbase, zero_add, neg_zero, add_zero, entryVector_zero, sum_const] at key
  have h1 : (d.factorial : ℚ) * D.raisedCoefficient M α = revSign d * ∑ p with D.entry α.1 p = α.2,
      altResidue (D.element M + entryVector α.1 p 1) (d + 1 - D.bigN M) := by
    rw [raisedCoefficient, mul_sum, mul_sum]
    refine sum_congr rfl fun p _ ↦ factorial_mul_rectangleCoefficient (fun h q ↦ ?_) hN
    have := hnonneg h q
    simp only [Pi.add_apply, entryVector_apply]
    split_ifs <;> omega
  have h2 := factorial_eq_altResidue hT hOne
  have hf : (d.factorial : ℚ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
  by_cases hm : D.mult α = 0
  · rw [raisedCoefficient, card_eq_zero.mp hm, sum_empty, hm, Nat.cast_zero]
  · have hm' : (D.mult α : ℚ) ≠ 0 := by exact_mod_cast hm
    refine mul_left_cancel₀ (mul_ne_zero hf hm') ?_
    rw [← smul_sum] at key
    change D.mult α • _ = D.mult α • D.mult α • _ at key
    rw [nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at key
    linear_combination (D.mult α : ℚ) * h1 + revSign d * key - (D.mult α : ℚ) ^ 2 * h2

/-- The coefficients for the complements. -/
private theorem movedCoefficient_dual_eq (hd : 0 < d)
    (hmult : ∑ α ∈ D.groups, D.mult α ^ 2 = d ^ 2 + 2)
    (hlarge : ∀ k, 0 < k → k < d → ∀ S : Role → Finset (Fin d), (∀ h, #(S h) = k) →
      ∀ e : ℤ, |e| ≤ 1 → (d ^ 2 + 3 + d * (4 * d + 2) : ℤ) <
        |∑ h, ∑ p ∈ S h, D.changed M h p - k * D.bigN M + e * bigL l M|)
    (hnonneg : ∀ h p, bigL l M ≤ D.element M h p)
    (hnonneg' : ∀ h p, bigL l M ≤ D.dual.element M h p) (hN : 2 * d ≤ D.bigN M)
    (α β : Role × ℤ) : D.dual.movedCoefficient l M (D.dualGroup β) (D.dualGroup α) =
      D.movedCoefficient l M α β := by
  have hL : 0 ≤ bigL l M := by unfold bigL; positivity
  have hf : (d.factorial : ℚ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
  have key := compare_changed (l := l) (α := α) (β := β) (κ := fun h p ↦ -groupSize (D.entry h) p)
    (κ' := 0) (a := 1) (b := 0) (c := d + 1) (a' := 0) (b' := -1) (c' := 1) (.inr rfl) hmult
    hlarge (fun h p q h1 ↦ by rw [groupSize_congr h1]) (fun h p q h1 ↦ rfl)
    abs_neg_groupSize_le (by simp) (by simp) (by simp) (abs_of_nonneg (by positivity)).le
    (by simp) (by rw [sum_neg_groupSize hmult]; simp; ring)
  have hdual (h : Role) (p : Fin d) : D.dual.element M h p.rev =
      D.bigN M - D.changed M h p - 1 - later (D.entry h) p := by
    have h1 : later (D.entry h) p =
        #{q | q < p.rev ∧ D.dual.entry h q = D.dual.entry h p.rev} := by
      have := later_rev (D.entry h) p.rev
      rw [Fin.rev_rev] at this
      rw [this]
      simp [dual]
    rw [element, ← h1]
    simp only [changed, bigN, dual, Fin.rev_rev, sub_sub_cancel]
    ring
  have hterm (p q : Fin d) : (d.factorial : ℚ) * rectangleCoefficient (D.dual.bigN M)
      (D.dual.element M + entryVector β.1 q.rev (bigL l M + 1) +
        entryVector α.1 p.rev (-bigL l M)) =
      revSign d * altResidue (D.changed M + 0 + (fun h p ↦ (later (D.entry h) p : ℤ)) +
        entryVector α.1 p (bigL l M + 0) + entryVector β.1 q (-bigL l M + -1)) (1 - D.bigN M) := by
    have hN' : D.dual.bigN M = 2 * D.bigN M := by simp only [bigN, dual]; ring
    have h1 := nonneg_add_entryVector hL hnonneg' (by omega : 0 ≤ bigL l M + 1) le_rfl
      β.1 α.1 q.rev p.rev
    rw [factorial_mul_rectangleCoefficient h1 (by omega), altResidue_neg_rev h1]
    have h2 : (fun h i ↦ -(D.dual.element M + entryVector β.1 q.rev (bigL l M + 1) +
        entryVector α.1 p.rev (-bigL l M)) h i.rev) = fun h i ↦ (D.changed M + 0 +
        (fun h p ↦ (later (D.entry h) p : ℤ)) + entryVector α.1 p (bigL l M + 0) +
        entryVector β.1 q (-bigL l M + -1)) h i + (1 - D.bigN M) := by
      ext h i
      simp only [Pi.add_apply, Pi.zero_apply, entryVector_apply, hdual, Fin.rev_inj]
      split_ifs <;> ring
    rw [h2, altResidue_add_const, hN']
    congr 2
    ring
  have hrev (α : Role × ℤ) (F : Fin d → ℚ) :
      ∑ p with D.dual.entry (D.dualGroup α).1 p = (D.dualGroup α).2, F p =
        ∑ p with D.entry α.1 p = α.2, F p.rev := by
    refine sum_equiv Fin.revPerm (fun p ↦ ?_) fun p _ ↦ by simp
    simp [dual, dualGroup]
  refine mul_left_cancel₀ hf ?_
  rw [movedCoefficient, movedCoefficient, hrev β, sum_congr rfl fun q _ ↦ hrev α _, sum_comm]
  change (d.factorial : ℚ) * ∑ p with D.entry α.1 p = α.2, ∑ q with D.entry β.1 q = β.2,
    rectangleCoefficient (D.dual.bigN M) (D.dual.element M + entryVector β.1 q.rev (bigL l M + 1) +
      entryVector α.1 p.rev (-bigL l M)) = _
  simp only [mul_sum, hterm]
  simp only [← mul_sum]
  rw [← key, ← element_eq']
  simp only [mul_sum]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
  rw [factorial_mul_rectangleCoefficient
    (nonneg_add_entryVector hL hnonneg (by omega) le_rfl _ _ _ _) hN, add_zero]

end Proof

variable (D : EntryLists d) (l M : ℕ)

private theorem element_lt_of_lt {h : Role} {p q : Fin d} (hpq : p < q)
    (h1 : D.entry h p = D.entry h q) : D.element M h q < D.element M h p := by
  have h2 : #{i | i < p ∧ D.entry h i = D.entry h p} <
      #{i | i < q ∧ D.entry h i = D.entry h q} := by
    refine card_lt_card ((ssubset_iff_of_subset fun i hi ↦ ?_).mpr ⟨p, ?_, ?_⟩)
    · simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact ⟨hi.1.trans hpq, hi.2.trans h1⟩
    · simp [hpq, h1]
    · simp
  rw [element, element, changed_congr h1]
  omega

/-- The elements of a list are the integers from `s - m` to `s - 1` for the groups of the list. -/
theorem exists_element_iff (h : Role) (t : ℤ) : (∃ p, D.element M h p = t) ↔
    ∃ p, D.changed M h p - D.mult (h, D.entry h p) ≤ t ∧ t < D.changed M h p := by
  have hsize (p) : D.mult (h, D.entry h p) = groupSize (D.entry h) p := rfl
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨p, ?_, ?_⟩
    · rw [element_eq, hsize]; omega
    · rw [element]; omega
  · rintro ⟨p, h1, h2⟩
    let s : Finset (Fin d) := {q | D.entry h q = D.entry h p}
    have hs (q) (hq : q ∈ s) : D.entry h q = D.entry h p := (mem_filter.mp hq).2
    have hinj : Set.InjOn (D.element M h) s := by
      intro q hq r hr hqr
      by_contra hne
      rcases lt_or_gt_of_ne hne with h3 | h3
      · exact (D.element_lt_of_lt M h3 ((hs q hq).trans (hs r hr).symm)).ne hqr.symm
      · exact (D.element_lt_of_lt M h3 ((hs r hr).trans (hs q hq).symm)).ne hqr
    have himage : s.image (D.element M h) =
        Ico (D.changed M h p - groupSize (D.entry h) p) (D.changed M h p) := by
      refine eq_of_subset_of_card_le (fun t ht ↦ ?_) ?_
      · obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
        rw [mem_Ico, ← changed_congr (hs q hq), ← groupSize_congr (hs q hq), element_eq]
        have := groupSize_eq (D.entry h) q
        omega
      · rw [card_image_of_injOn hinj, Int.card_Ico, sub_sub_cancel, Int.toNat_natCast]
        rfl
    obtain ⟨q, -, hq⟩ := mem_image.mp (himage.symm ▸ mem_Ico.mpr ⟨hsize p ▸ h1, h2⟩)
    exact ⟨q, hq⟩

/-- For large `M` the elements of every list are numbered in decreasing order. -/
theorem eventually_strictAnti_element (hanti : ∀ h, Antitone (D.entry h)) :
    ∀ᶠ M : ℕ in atTop, ∀ h, StrictAnti (D.element M h) := by
  let Z : ℤ := ∑ h, ∑ p, |D.shift h (D.entry h p)|
  have hZ (h p) : |D.shift h (D.entry h p)| ≤ Z :=
    (single_le_sum (f := fun p ↦ |D.shift h (D.entry h p)|) (fun _ _ ↦ abs_nonneg _)
      (mem_univ p)).trans (single_le_sum (f := fun h ↦ ∑ p, |D.shift h (D.entry h p)|)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ h))
  filter_upwards [eventually_ge_atTop (2 * Z + 1 + d).toNat] with M hM h p q hpq
  rcases (hanti h hpq.le).eq_or_lt with h1 | h1
  · exact D.element_lt_of_lt M hpq h1.symm
  have h2 : 2 * Z + 1 + d ≤ M := Int.toNat_le.mp hM
  have h3 : (M : ℤ) ^ 2 * (D.entry h q + 1) ≤ M ^ 2 * D.entry h p :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : (M : ℤ) * (D.shift h (D.entry h q) - D.shift h (D.entry h p)) ≤ M * (2 * Z) :=
    mul_le_mul_of_nonneg_left (by have := abs_le.mp (hZ h p); have := abs_le.mp (hZ h q); omega)
      (Int.natCast_nonneg M)
  have h5 : (M : ℤ) * (2 * Z + 1 + d) ≤ M * M :=
    mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg M)
  have h6 : (groupSize (D.entry h) p : ℤ) ≤ d := by exact_mod_cast groupSize_le _ p
  have h7 : 0 ≤ (M : ℤ) * d := by positivity
  have h8 := (abs_nonneg _).trans (hZ h p)
  rw [element_eq h p, element, changed, changed]
  linarith

/-- For large even `M`, raising one element of a group `α` by one gives the coefficients with sum
`m_α`, and the sums of coefficients with two changed elements agree for the lists and for the lists
of the complements. The changed lists are assumed to have the coefficient one, and no choice of
`k` entries in each of them has the sum `k N` for `0 < k < d`. -/
theorem eventually_coefficients_eq (hanti : ∀ h, Antitone (D.entry h))
    (hbound : ∀ h p, l < D.entry h p ∧ D.entry h p < D.n - l)
    (hmult : ∑ α ∈ D.groups, D.mult α ^ 2 = d ^ 2 + 2)
    (hsep : ∀ᶠ M : ℕ in atTop, Even M → ∀ k, 0 < k → k < d → ∀ S : Role → Finset (Fin d),
      (∀ h, #(S h) = k) → ∑ h, ∑ p ∈ S h, D.changed M h p ≠ k * D.bigN M)
    (hOne : ∀ᶠ M : ℕ in atTop, Even M →
      ∃ T, D.IsChangedTriple M T ∧ LR.coefficient T.left T.right T.output = 1) :
    ∀ᶠ M : ℕ in atTop, Even M → (∀ α, D.raisedCoefficient M α = D.mult α) ∧
      ∀ α β, D.dual.movedCoefficient l M (D.dualGroup β) (D.dualGroup α) =
        D.movedCoefficient l M α β := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp [groups] at hmult
    · exact h
  have hn : 1 ≤ D.n := by
    have := hbound .left ⟨0, hd⟩
    omega
  filter_upwards [eventually_lt_abs l hsep (d ^ 2 + 3 + d * (4 * d + 2)),
    eventually_bigL_le fun h p ↦ (hbound h p).1,
    eventually_bigL_le (D := D.dual) (l := l) fun h p ↦ (by
      have := hbound h p.rev; simp only [dual]; omega),
    hOne, eventually_ge_atTop (2 * d)] with M h1 h2 h3 h4 h5 hM
  have hN : 2 * (d : ℤ) ≤ D.bigN M := by
    have h6 : (2 * d : ℤ) ≤ M := by exact_mod_cast h5
    have h7 : (M : ℤ) ≤ M ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero M
    exact (h6.trans h7).trans (le_mul_of_one_le_right (by positivity) hn)
  have hL : 0 ≤ bigL l M := by unfold bigL; positivity
  exact ⟨raisedCoefficient_eq hd hanti hmult (h1 hM) (fun h p ↦ hL.trans (h2 hM h p)) hN (h4 hM),
    movedCoefficient_dual_eq hd hmult (h1 hM) (h2 hM) (h3 hM) hN⟩

end EntryLists

end QtSelection.ContentRule
