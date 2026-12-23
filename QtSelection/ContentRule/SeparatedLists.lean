import QtSelection.ContentRule.Enlarged
import QtSelection.ContentRule.ResidualArc
import QtSelection.ContentRule.RowPairing

/-!
# The lists of column lengths

The column lengths of a triple give three lists of integers. The form `E` of the row lengths of
two triples counts the pairs of entries in the same list whose order is reversed. Adding rows to
a triple adds a constant to its lists, and complementation gives the dual lists. If `E` has the
value one for a triple with itself, then the squares of the multiplicities in its lists have the
sum `d ^ 2 + 2`.

This sum implies that the multiplicities have greatest common divisor one. So for two triples with
different multiplicities, there are integers attached to the values in the lists that separate the
common values, and for `0 < k < d` they separate the sums of `k` entries in each list from `k n`.
-/

noncomputable section

namespace QtSelection.ContentRule

open Finset Filter

section Form

/-- A sum over the three diagrams. -/
private theorem sum_role {A : Type*} [AddCommMonoid A] (f : Role → A) :
    ∑ r, f r = f .left + f .right + f .output := by
  have h : (univ : Finset Role) = {.left, .right, .output} := rfl
  rw [h, sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]

/-- The length of a row is the number of columns that meet it. -/
private theorem rowLen_eq_card {Y : YoungDiagram} {d : ℕ} (hd : Y.rowLen 0 ≤ d) (i : ℕ) :
    Y.rowLen i = #{p : Fin d | i < Y.colLen p} := by
  have h := (Y.rowLen_anti 0 i (Nat.zero_le _)).trans hd
  simp only [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
  rw [Fin.card_filter_val_lt, min_eq_right h]

/-- A telescoping sum over the first `c` of `N` indices. -/
private theorem sum_ite_sub {N c : ℕ} (hc : c ≤ N) (f : ℕ → ℤ) :
    ∑ i : Fin N, (if i.val < c then f (i + 1) - f i else 0) = f c - f 0 := by
  rw [Fin.sum_univ_eq_sum_range fun i ↦ if i < c then f (i + 1) - f i else 0, ← sum_filter,
    ← sum_range_sub]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  omega

/-- Summation by parts, where the first factors are the lengths of the rows. -/
private theorem sum_rowLen_mul {Y : YoungDiagram} {d N : ℕ} (hd : Y.rowLen 0 ≤ d)
    (hN : Y.colLen 0 ≤ N) (f : ℕ → ℤ) :
    ∑ i : Fin N, (Y.rowLen i : ℤ) * (f (i + 1) - f i) = ∑ p : Fin d, (f (Y.colLen p) - f 0) := by
  simp only [rowLen_eq_card hd, card_filter, Nat.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← sum_ite_sub ((Y.colLen_anti 0 p (Nat.zero_le _)).trans hN)]
  exact sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- Each entry is less than `c` or at least `c`. -/
private theorem card_lt_add_card_le {e : ℕ} (g : Fin e → ℕ) (c : ℕ) :
    (#{q | g q < c} : ℤ) + #{q | c ≤ g q} = e := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin e))) (g · < c)
  simp only [not_lt, card_univ, Fintype.card_fin] at h
  exact_mod_cast h

/-- The part of the form `E` of the row lengths that belongs to an input. -/
private theorem sum_input {Y Z O : YoungDiagram} {d e N : ℕ} (hd : Y.rowLen 0 ≤ d)
    (he : Z.rowLen 0 ≤ e) (hN : Y.colLen 0 ≤ N) (hO : O.rowLen 0 = e) :
    ∑ i : Fin N, (Y.rowLen i : ℤ) * (Z.rowLen i - if i.val = 0 then (O.rowLen i : ℤ) else
      Z.rowLen (i - 1)) = -(∑ p : Fin d, #{q : Fin e | Z.colLen q < Y.colLen p} : ℕ) := by
  let f : ℕ → ℤ := fun i ↦ #{q : Fin e | i ≤ Z.colLen q}
  have h (i : ℕ) : (Z.rowLen i : ℤ) = f (i + 1) := by rw [rowLen_eq_card he]; rfl
  have h0 : f 0 = e := by simp [f]
  rw [Nat.cast_sum, ← sum_neg_distrib]
  convert sum_rowLen_mul hd hN f using 2 with i _ p
  · split_ifs with hi
    · rw [h, hi, hO, h0]
    · rw [h, h, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
  · have := card_lt_add_card_le (fun q : Fin e ↦ Z.colLen q) (Y.colLen p)
    rw [h0]
    simp only [f]
    linarith

/-- The part of the form `E` of the row lengths that belongs to the output. -/
private theorem sum_output {Y Z : YoungDiagram} {d e N : ℕ} (hd : Y.rowLen 0 ≤ d)
    (he : Z.rowLen 0 = e) (hN : Y.colLen 0 ≤ N) (hN' : Z.colLen 0 ≤ N) :
    ∑ i : Fin N, (Y.rowLen i : ℤ) * (Z.rowLen i - if i.val + 1 < N then (Z.rowLen (i + 1) : ℤ)
      else 0) = d * e - (∑ p : Fin d, #{q : Fin e | Y.colLen p < Z.colLen q} : ℕ) := by
  have h := sum_rowLen_mul hd hN fun i ↦ -(Z.rowLen i : ℤ)
  have hd' : ((d : ℤ) * e) = ∑ _ : Fin d, (e : ℤ) := by simp
  rw [hd', Nat.cast_sum, ← sum_sub_distrib]
  convert h using 2 with i _ p
  · split_ifs with hi
    · ring
    · have h0 : Z.rowLen (i + 1) = 0 := by
        by_contra h0
        have := (YoungDiagram.mem_iff_lt_colLen.mp
          (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h0))).trans_le hN'
        omega
      rw [h0]; ring
  · rw [he, rowLen_eq_card he.le]
    ring

/-- The triples of a list and two entries, counted list by list. -/
private theorem card_role_prod {d e : ℕ} (P : Role → Fin d → Fin e → Prop)
    [∀ r p q, Decidable (P r p q)] : #{x : Role × Fin d × Fin e | P x.1 x.2.1 x.2.2} =
      ∑ r, ∑ p, #{q | P r p q} := by
  simp only [card_filter, Fintype.sum_prod_type]

/-- The form `E` of the row lengths counts pairs in the three lists. -/
theorem rowForm_rowLen_eq {U V : DiagramTriple} {d e N : ℕ}
    (hd : U.output.rowLen 0 = d) (he : V.output.rowLen 0 = e)
    (hdU : ∀ r, (U.diagram r).rowLen 0 ≤ d) (heV : ∀ r, (V.diagram r).rowLen 0 ≤ e)
    (hNU : ∀ r, (U.diagram r).colLen 0 ≤ N) (hNV : ∀ r, (V.diagram r).colLen 0 ≤ N)
    (n : ℤ) (s s' : Role → ℤ → ℤ) :
    rowForm (rowPosition (N := N)) ℤ (fun p ↦ (U.diagram p.1).rowLen p.2)
        (fun p ↦ (V.diagram p.1).rowLen p.2) =
      d * e - #{x : Role × Fin d × Fin e |
        (columnLists e n V s').entry x.1 x.2.2 < (columnLists d n U s).entry x.1 x.2.1} := by
  have hrev : ∑ p, #{q | (columnLists e n V s').entry .output q <
      (columnLists d n U s).entry .output p} =
        ∑ p : Fin d, #{q : Fin e | U.output.colLen p < V.output.colLen q} := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine sum_congr rfl fun p _ ↦ card_equiv Fin.revPerm fun q ↦ ?_
    simp only [columnLists, mem_filter, mem_univ, true_and, Fin.revPerm_apply, Fin.rev_rev]
    omega
  have hl : ∑ p, #{q | (columnLists e n V s').entry .left q <
      (columnLists d n U s).entry .left p} =
        ∑ p : Fin d, #{q : Fin e | V.left.colLen q < U.left.colLen p} :=
    sum_congr rfl fun p _ ↦ congrArg card (filter_congr fun q _ ↦ Nat.cast_lt)
  have hr : ∑ p, #{q | (columnLists e n V s').entry .right q <
      (columnLists d n U s).entry .right p} =
        ∑ p : Fin d, #{q : Fin e | V.right.colLen q < U.right.colLen p} :=
    sum_congr rfl fun p _ ↦ congrArg card (filter_congr fun q _ ↦ Nat.cast_lt)
  rw [card_role_prod fun r p q ↦
    (columnLists e n V s').entry r q < (columnLists d n U s).entry r p, sum_role, hrev, hl, hr]
  rw [rowForm_rowPosition, Fintype.sum_prod_type, sum_role]
  simp only [rowBefore, dite_eq_ite, DiagramTriple.diagram]
  rw [sum_input (Y := U.left) (Z := V.left) (hdU .left) (heV .left) (hNU .left) he,
    sum_input (Y := U.right) (Z := V.right) (hdU .right) (heV .right) (hNU .right) he,
    sum_output hd.le he (hNU .output) (hNV .output)]
  simp only [Nat.cast_add]
  ring

end Form

section Added

/-- The lists of a triple with added rows. -/
theorem columnLists_enlargedTriple {T : DiagramTriple} {d n h : ℕ} (s : Role → ℤ → ℤ)
    (_hd : ∀ r, (T.diagram r).rowLen 0 ≤ d) (hn : T.output.colLen 0 ≤ n)
    (hIn : ∀ r, (T.diagram r).colLen 0 ≤ T.output.colLen 0) (r : Role) (p : Fin d) :
    (columnLists d (n + 3 * h) (enlargedTriple d n h T) s).entry r p =
      (columnLists d n T s).entry r p + h := by
  have key (r : Role) (q : Fin d) : ((enlargedTriple d n h T).diagram r).colLen q =
      (T.diagram r).colLen q + (rectangleHeight (n + h) (n + h) r - rectangleHeight n n r) := by
    have h1 : (T.diagram r).colLen q ≤ n :=
      (((T.diagram r).colLen_anti 0 q (Nat.zero_le _)).trans (hIn r)).trans hn
    rw [enlargedTriple, colLen_complementTriple _ r q.isLt,
      colLen_complementTriple _ r (by omega), show d - 1 - (d - 1 - q.val) = q by omega]
    cases r <;> simp only [rectangleHeight] <;> omega
  cases r
  · have := key .left p
    simp only [rectangleHeight, DiagramTriple.diagram] at this
    simp only [columnLists, this]
    omega
  · have := key .right p
    simp only [rectangleHeight, DiagramTriple.diagram] at this
    simp only [columnLists, this]
    omega
  · have := key .output p.rev
    simp only [rectangleHeight, DiagramTriple.diagram] at this
    simp only [columnLists, this]
    omega

/-- The lists of the complements are the dual lists. -/
theorem columnLists_dual {U : DiagramTriple} {d n : ℕ} (s : Role → ℤ → ℤ)
    (_hd : ∀ r, (U.diagram r).rowLen 0 ≤ d)
    (hn : ∀ r, (U.diagram r).colLen 0 ≤ rectangleHeight n n r) :
    (columnLists d n U s).dual =
      columnLists d (2 * n) (complementTriple d n n U) (columnLists d n U s).dual.shift := by
  have key (r : Role) (q : Fin d) : (((complementTriple d n n U).diagram r).colLen q : ℤ) =
      rectangleHeight n n r - (U.diagram r).colLen q.rev := by
    have h1 := ((U.diagram r).colLen_anti 0 q.rev (Nat.zero_le _)).trans (hn r)
    rw [colLen_complementTriple _ r q.isLt, ← Nat.cast_sub h1, Fin.val_rev]
    congr 3
    omega
  unfold EntryLists.dual
  simp only [columnLists]
  congr 1
  funext r p
  cases r
  · exact (key .left p).symm
  · exact (key .right p).symm
  · have := key .output p.rev
    simp only [rectangleHeight, DiagramTriple.diagram] at this
    simp only [this]
    push_cast
    ring

end Added

section Pairs

variable {d : ℕ}

/-- A sum over the entries of a list as a sum over its values. -/
private theorem sum_comp_entry (g : Fin d → ℤ) {I : Finset ℤ} (hI : ∀ p, g p ∈ I) (F : ℤ → ℤ) :
    ∑ p, F (g p) = ∑ i ∈ I, #{p | g p = i} * F i := by
  rw [← sum_fiberwise_of_maps_to fun p _ ↦ hI p]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_congr rfl fun p hp ↦ congrArg F (mem_filter.mp hp).2, sum_const, nsmul_eq_mul]

/-- The number of pairs of equal entries is the sum of the squares of the multiplicities. -/
private theorem card_pairs_eq (g : Fin d → ℤ) {I : Finset ℤ} (hI : ∀ p, g p ∈ I) :
    #{p : Fin d × Fin d | g p.1 = g p.2} = ∑ i ∈ I, #{p | g p = i} ^ 2 := by
  have h := sum_comp_entry g hI fun i ↦ #{p | g p = i}
  have h' : #{p : Fin d × Fin d | g p.1 = g p.2} = ∑ p, #{q | g q = g p} := by
    rw [card_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun p _ ↦ by rw [card_filter]; simp only [eq_comm]
  rw [h']
  zify
  rw [h]
  exact sum_congr rfl fun i _ ↦ (sq _).symm

/-- Each pair of different entries is counted in one order. -/
private theorem two_mul_card_lt (g : Fin d → ℤ) :
    2 * #{p : Fin d × Fin d | g p.2 < g p.1} + #{p : Fin d × Fin d | g p.1 = g p.2} = d ^ 2 := by
  have h1 : #{p : Fin d × Fin d | g p.1 < g p.2} = #{p : Fin d × Fin d | g p.2 < g p.1} :=
    card_equiv (Equiv.prodComm _ _) fun p ↦ by simp
  have h2 : ∑ p : Fin d × Fin d, ((if g p.2 < g p.1 then 1 else 0) +
      (if g p.1 < g p.2 then 1 else 0) + if g p.1 = g p.2 then 1 else 0) = d ^ 2 := by
    rw [sum_congr rfl fun p _ ↦ show _ = 1 by
      rcases lt_trichotomy (g p.1) (g p.2) with h | h | h
      · simp [h, h.ne, h.not_gt]
      · simp [h]
      · simp [h, h.ne', h.not_gt]]
    simp [sq]
  simp only [sum_add_distrib, ← card_filter, h1] at h2
  omega

/-- The sum of the squares of the multiplicities in the three lists. -/
theorem sum_mult_sq {U : DiagramTriple} {d N : ℕ} (hd : U.output.rowLen 0 = d)
    (hdU : ∀ r, (U.diagram r).rowLen 0 ≤ d) (hNU : ∀ r, (U.diagram r).colLen 0 ≤ N)
    (hSelf : rowForm (rowPosition (N := N)) ℤ (fun p ↦ (U.diagram p.1).rowLen p.2)
        (fun p ↦ (U.diagram p.1).rowLen p.2) = 1) (n : ℤ) (s : Role → ℤ → ℤ) :
    ∑ α ∈ (columnLists d n U s).groups, (columnLists d n U s).mult α ^ 2 = d ^ 2 + 2 := by
  let D := columnLists d n U s
  let I : Finset ℤ := univ.image fun q : Role × Fin d ↦ D.entry q.1 q.2
  have hI (h p) : D.entry h p ∈ I := mem_image_of_mem (fun q : Role × Fin d ↦ _) (mem_univ (h, p))
  have h1 : ∑ α ∈ D.groups, D.mult α ^ 2 =
      ∑ h, #{p : Fin d × Fin d | D.entry h p.1 = D.entry h p.2} := by
    rw [sum_congr rfl fun h _ ↦ card_pairs_eq _ (hI h), ← sum_product']
    refine sum_subset (fun α hα ↦ ?_) fun α _ hα ↦ ?_
    · obtain ⟨q, -, rfl⟩ := mem_image.mp hα
      exact mem_product.mpr ⟨mem_univ _, hI _ _⟩
    · refine sq_eq_zero_iff.mpr (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p _ hp ↦ hα ?_))
      exact mem_image.mpr ⟨(α.1, p), mem_univ _, Prod.ext rfl hp⟩
  have h2 := rowForm_rowLen_eq hd hd hdU hdU hNU hNU n s s
  have h3 : #{x : Role × Fin d × Fin d | D.entry x.1 x.2.2 < D.entry x.1 x.2.1} =
      ∑ h, #{p : Fin d × Fin d | D.entry h p.2 < D.entry h p.1} := by
    simp only [card_filter, Fintype.sum_prod_type]
  have h4 := sum_congr (rfl : (univ : Finset Role) = univ) fun h _ ↦ two_mul_card_lt (D.entry h)
  rw [sum_add_distrib, ← mul_sum, ← h3, ← h1, sum_const, card_univ,
    show Fintype.card Role = 3 from rfl, smul_eq_mul] at h4
  rw [hSelf] at h2
  zify at h4 ⊢
  linarith

end Pairs

section Shifts

variable {d : ℕ}

/-- For `0 < k < d`, no choice of entries has `k / d` times all multiplicities. -/
private theorem exists_card_ne {k : ℕ} (hk : 0 < k) (hkd : k < d) {x : Role → Fin d → ℤ}
    (hxx : ∑ h, #{p : Fin d × Fin d | x h p.1 = x h p.2} = d ^ 2 + 2)
    (S : Role → Finset (Fin d)) :
    ∃ h i, d * #{p ∈ S h | x h p = i} ≠ k * #{p | x h p = i} := by
  by_contra! hS
  obtain ⟨D, K, hDK, hD, hK⟩ := Nat.exists_coprime d k
  have hg : 0 < d.gcd k := Nat.gcd_pos_of_pos_right _ hk
  have hm (h i) : D ∣ #{p | x h p = i} := by
    refine hDK.dvd_of_dvd_mul_left ⟨#{p ∈ S h | x h p = i}, Nat.eq_of_mul_eq_mul_right hg ?_⟩
    have := hS h i
    nlinarith
  have h1 : D ^ 2 ∣ d ^ 2 + 2 := by
    rw [← hxx]
    refine dvd_sum fun h _ ↦ ?_
    rw [card_pairs_eq (x h) fun p ↦ mem_image_of_mem _ (mem_univ p)]
    exact dvd_sum fun i _ ↦ pow_dvd_pow_of_dvd (hm h i) 2
  have h2 : D ^ 2 ∣ 2 := (Nat.dvd_add_right (pow_dvd_pow_of_dvd ⟨_, hD⟩ 2)).mp h1
  have h3 := Nat.le_of_dvd two_pos h2
  have h4 : D < 2 := by nlinarith
  have h5 : D ≠ 0 := by rintro rfl; omega
  obtain rfl : D = 1 := by omega
  have := Nat.le_of_dvd hk (Nat.gcd_dvd_right d k)
  omega

/-- There is a function whose sums over the choices of `k` entries in each list are not `k / d`
times the sum over all entries. -/
private theorem exists_weights {x : Role → Fin d → ℤ}
    (hxx : ∑ h, #{p : Fin d × Fin d | x h p.1 = x h p.2} = d ^ 2 + 2) :
    ∃ f : Role → ℤ → ℤ, ∀ S : Role → Finset (Fin d), 0 < #(S .left) → #(S .left) < d →
      (d : ℤ) * ∑ h, ∑ p ∈ S h, f h (x h p) ≠ #(S .left) * ∑ h, ∑ p, f h (x h p) := by
  classical
  let c (h : Role) (i : ℤ) : ℕ := Encodable.encode ((match h with
    | .left => 0
    | .right => 1
    | .output => 2 : ℕ), i)
  have hc {h h' i i'} : c h i = c h' i' ↔ h = h' ∧ i = i' := by
    simp only [c, Encodable.encode_inj, Prod.mk.injEq]
    refine and_congr_left fun _ ↦ ?_
    cases h <;> cases h' <;> simp
  let q (S : Role → Finset (Fin d)) : Polynomial ℤ := ∑ h, ∑ p ∈ S h, .X ^ c h (x h p)
  let P (S : Role → Finset (Fin d)) : Polynomial ℤ :=
    .C (d : ℤ) * q S - .C (#(S .left) : ℤ) * q fun _ ↦ univ
  have hq (S h i) : (q S).coeff (c h i) = #{p ∈ S h | x h p = i} := by
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, hc]
    rw [sum_eq_single h (fun h' _ hne ↦ by simp [hne.symm]) (by simp)]
    simp [eq_comm]
  have hP : ∏ S with 0 < #(S .left) ∧ #(S .left) < d, P S ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun S hS h0 ↦ ?_
    obtain ⟨-, hk, hkd⟩ := mem_filter.mp hS
    obtain ⟨h, i, hne⟩ := exists_card_ne hk hkd hxx S
    refine hne ?_
    have := congrArg (Polynomial.coeff · (c h i)) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hq, Polynomial.coeff_zero] at this
    exact_mod_cast sub_eq_zero.mp this
  obtain ⟨B, hB⟩ : ∃ B, (∏ S with 0 < #(S .left) ∧ #(S .left) < d, P S).eval B ≠ 0 := by
    by_contra! h
    exact hP (Polynomial.funext fun B ↦ by rw [h, Polynomial.eval_zero])
  refine ⟨fun h i ↦ B ^ c h i, fun S hk hkd h ↦ ?_⟩
  rw [Polynomial.eval_prod] at hB
  refine prod_ne_zero_iff.mp hB S (mem_filter.mpr ⟨mem_univ S, hk, hkd⟩) ?_
  simpa [P, q, Polynomial.eval_finsetSum, sub_eq_zero] using h

/-- If the multiplicities of `x` and `y` are different, then there are integers attached to the
values, with sum zero over the entries of `x` and `y`, that differ by a nonzero constant. -/
private theorem exists_separated {e : ℕ} (hd : 0 < d) {x : Role → Fin d → ℤ}
    {y : Role → Fin e → ℤ}
    (hxx : ∑ h, #{p : Fin d × Fin d | x h p.1 = x h p.2} = d ^ 2 + 2)
    (hyy : ∑ h, #{p : Fin e × Fin e | y h p.1 = y h p.2} = e ^ 2 + 2)
    (hne : ¬ ∀ h i, #{p | x h p = i} = #{p | y h p = i}) :
    ∃ (a b : Role → ℤ → ℤ) (R : ℤ), 0 < R ∧ ∑ h, ∑ p, a h (x h p) = 0 ∧
      ∑ h, ∑ p, b h (y h p) = 0 ∧ ∀ h i, a h i = b h i - R := by
  let I : Finset ℤ := (univ.image fun q : Role × Fin d ↦ x q.1 q.2) ∪
    univ.image fun q : Role × Fin e ↦ y q.1 q.2
  have hxI (h p) : x h p ∈ I :=
    mem_union_left _ (mem_image_of_mem (fun q : Role × Fin d ↦ x q.1 q.2) (mem_univ (h, p)))
  have hyI (h q) : y h q ∈ I :=
    mem_union_right _ (mem_image_of_mem (fun q : Role × Fin e ↦ y q.1 q.2) (mem_univ (h, q)))
  let δ (h : Role) (i : ℤ) : ℤ := e * #{p | x h p = i} - d * #{q | y h q = i}
  have hR : (e : ℤ) * ∑ h, ∑ p, δ h (x h p) - d * ∑ h, ∑ q, δ h (y h q) =
      ∑ h, ∑ i ∈ I, δ h i ^ 2 := by
    rw [sum_congr rfl fun h _ ↦ sum_comp_entry (x h) (hxI h) (δ h),
      sum_congr rfl fun h _ ↦ sum_comp_entry (y h) (hyI h) (δ h)]
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun h _ ↦ sum_congr rfl fun i _ ↦ by simp only [δ]; ring
  have hR0 : 0 < ∑ h, ∑ i ∈ I, δ h i ^ 2 := by
    have h0 (h : Role) : 0 ≤ ∑ i ∈ I, δ h i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
    refine (sum_nonneg fun h _ ↦ h0 h).lt_of_ne fun h00 ↦ hne ?_
    have h1 (h i) (hi : i ∈ I) : (e : ℤ) * #{p | x h p = i} = d * #{q | y h q = i} := by
      have h2 := (sum_eq_zero_iff_of_nonneg fun h _ ↦ h0 h).mp h00.symm h (mem_univ h)
      have h3 := (sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp h2 i hi
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp h3)
    have h2 : (e : ℤ) ^ 2 * (d ^ 2 + 2) = d ^ 2 * (e ^ 2 + 2) := by
      rw [sum_congr rfl fun h _ ↦ card_pairs_eq _ (hxI h)] at hxx
      rw [sum_congr rfl fun h _ ↦ card_pairs_eq _ (hyI h)] at hyy
      zify at hxx hyy
      rw [← hxx, ← hyy]
      simp only [mul_sum, ← mul_pow]
      exact sum_congr rfl fun h _ ↦ sum_congr rfl fun i hi ↦ by rw [h1 h i hi]
    have h4 : e = d := by
      have : (e : ℤ) ^ 2 = d ^ 2 := by linarith
      exact_mod_cast (sq_eq_sq₀ (Int.natCast_nonneg e) (Int.natCast_nonneg d)).mp this
    subst h4
    intro h i
    by_cases hi : i ∈ I
    · exact_mod_cast mul_left_cancel₀ (Int.natCast_pos.mpr hd).ne' (h1 h i hi)
    · rw [filter_eq_empty_iff.mpr fun p _ (hp : x h p = i) ↦ hi (hp ▸ hxI h p),
        filter_eq_empty_iff.mpr fun q _ (hq : y h q = i) ↦ hi (hq ▸ hyI h q)]
  have h3 : #(univ : Finset Role) = 3 := rfl
  refine ⟨fun h i ↦ 3 * d * e * δ h i - e * ∑ h, ∑ p, δ h (x h p),
    fun h i ↦ 3 * d * e * δ h i - d * ∑ h, ∑ q, δ h (y h q), _, hR0, ?_, ?_, fun h i ↦ ?_⟩
  · simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, h3,
      nsmul_eq_mul]
    push_cast
    ring
  · simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, h3,
      nsmul_eq_mul]
    push_cast
    ring
  · rw [← hR]
    ring

/-- A linear polynomial with nonzero constant term has no large zeros. -/
private theorem eventually_mul_add_ne (X : ℤ) {Y : ℤ} (hY : Y ≠ 0) :
    ∀ᶠ M : ℕ in atTop, (M : ℤ) * X + Y ≠ 0 := by
  filter_upwards [eventually_gt_atTop Y.natAbs] with M hM h0
  exact hY (Int.eq_zero_of_abs_lt_dvd (m := M) ⟨-X, by linarith⟩
    (by rw [Int.abs_eq_natAbs]; exact_mod_cast hM))

/-- There are integers `a` and `b` attached to the values in the lists `x` and `y`, with sum zero
over all entries, such that `a < b` at the common values. For all large even `M` and `0 < k < d`,
no choice of `k` entries in each list `x` has changed entries `M² i + M a` with the sum `k M² n`. -/
theorem exists_shifts {d e : ℕ} (hd : 0 < d) (_he : 0 < e) (n : ℤ) (x : Role → Fin d → ℤ)
    (y : Role → Fin e → ℤ) (_hx : ∑ h, ∑ p, x h p = n * d) (_hy : ∑ h, ∑ p, y h p = n * e)
    (hxx : ∑ h, #{p : Fin d × Fin d | x h p.1 = x h p.2} = d ^ 2 + 2)
    (hyy : ∑ h, #{p : Fin e × Fin e | y h p.1 = y h p.2} = e ^ 2 + 2)
    (hne : ¬ ∀ h i, #{p | x h p = i} = #{p | y h p = i}) :
    ∃ a b : Role → ℤ → ℤ, ∑ h, ∑ p, a h (x h p) = 0 ∧ ∑ h, ∑ p, b h (y h p) = 0 ∧
      (∀ h p q, x h p = y h q → a h (x h p) < b h (y h q)) ∧
      ∀ᶠ M : ℕ in atTop, Even M → ∀ k, 0 < k → k < d → ∀ S : Role → Finset (Fin d),
        (∀ h, #(S h) = k) →
          ∑ h, ∑ p ∈ S h, ((M : ℤ) ^ 2 * x h p + M * a h (x h p)) ≠ k * (M ^ 2 * n) := by
  have h3 : #(univ : Finset Role) = 3 := rfl
  obtain ⟨a₀, b₀, R, hR, ha₀, hb₀, hab⟩ := exists_separated hd hxx hyy hne
  obtain ⟨f, hf⟩ := exists_weights hxx
  let a₁ (h : Role) (i : ℤ) : ℤ := 3 * d * f h i - ∑ h, ∑ p, f h (x h p)
  have h1 : ∀ᶠ C : ℕ in atTop, ∀ h p, a₁ h (x h p) < C * R :=
    eventually_all.mpr fun h ↦ eventually_all.mpr fun p ↦ by
      filter_upwards [eventually_gt_atTop (a₁ h (x h p)).toNat] with C hC
      have : (C : ℤ) ≤ C * R := le_mul_of_one_le_right (Int.natCast_nonneg C) hR
      omega
  have h2 : ∀ᶠ C : ℕ in atTop, ∀ S : Role → Finset (Fin d), 0 < #(S .left) → #(S .left) < d →
      (∀ h, #(S h) = #(S .left)) →
        (C : ℤ) * ∑ h, ∑ p ∈ S h, a₀ h (x h p) + ∑ h, ∑ p ∈ S h, a₁ h (x h p) ≠ 0 := by
    simp only [eventually_all]
    refine fun S hk hkd hS ↦ eventually_mul_add_ne _ fun h0 ↦ hf S hk hkd ?_
    simp only [a₁, sum_sub_distrib, ← mul_sum, sum_const, hS, h3, nsmul_eq_mul] at h0
    push_cast at h0
    linarith
  obtain ⟨C, hC, hC'⟩ := (h1.and h2).exists
  refine ⟨fun h i ↦ C * a₀ h i + a₁ h i, fun h i ↦ C * b₀ h i, ?_, ?_, fun h p q hpq ↦ ?_, ?_⟩
  · simp only [a₁, sum_add_distrib, sum_sub_distrib, ← mul_sum, ha₀, sum_const, h3, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · simp only [← mul_sum, hb₀, mul_zero]
  · have := hC h p
    simp only [hab, ← hpq]
    linarith
  · have h4 : ∀ᶠ M : ℕ in atTop, ∀ S : Role → Finset (Fin d), 0 < #(S .left) →
        #(S .left) < d → (∀ h, #(S h) = #(S .left)) →
          (M : ℤ) * (∑ h, ∑ p ∈ S h, x h p - #(S .left) * n) +
            ∑ h, ∑ p ∈ S h, (C * a₀ h (x h p) + a₁ h (x h p)) ≠ 0 := by
      simp only [eventually_all]
      refine fun S hk hkd hS ↦ eventually_mul_add_ne _ ?_
      simp only [sum_add_distrib, ← mul_sum]
      exact hC' S hk hkd hS
    filter_upwards [h4, eventually_gt_atTop 0] with M hM hM0 _ k hk hkd S hS h0
    obtain rfl := hS .left
    refine hM S hk hkd hS ((mul_eq_zero.mp ?_).resolve_left (Int.natCast_pos.mpr hM0).ne')
    rw [sum_congr rfl fun h _ ↦ sum_add_distrib, sum_add_distrib] at h0
    simp only [← mul_sum] at h0
    linear_combination h0

end Shifts

end QtSelection.ContentRule
