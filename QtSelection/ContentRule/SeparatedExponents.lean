import QtSelection.ContentRule.FlexibleTriples
import QtSelection.ContentRule.ResidualArc
import QtSelection.ContentRule.SeparatedLists
import QtSelection.ContentRule.SplitValues

/-!
# The exponents of a separated triple

A group of `m` equal entries in the lists of a separated triple gives the exponents
`s - m, …, s - 1`, where `s` is the changed entry. The size of the output given by these exponents
is one more than the sum of the sizes of the inputs. The rows of the changed triple at these
exponents have lengths with the signed sum one. For a second triple whose changed entries are larger
at the common values, this sum is the value of the form `E` for the two triples. We also show that
the complement of a separated triple is separated.

An exponent can be raised by one without a repetition only if it is the largest one of its group.
So the coefficients obtained by raising one exponent by one are the differences of the lengths of
consecutive rows of the changed triple.
-/

noncomputable section

namespace QtSelection.ContentRule

open Finset Filter

variable {d : ℕ}

section Counting

/-- A sum over the three diagrams. -/
private theorem sum_role {A : Type*} [AddCommMonoid A] (f : Role → A) :
    ∑ r, f r = f .left + f .right + f .output := by
  have h : (univ : Finset Role) = {.left, .right, .output} := rfl
  rw [h, sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]

private theorem sum_rev {A : Type*} [AddCommMonoid A] (f : Fin d → A) :
    ∑ p : Fin d, f p.rev = ∑ p, f p :=
  Equiv.sum_comp Fin.revPerm f

/-- The length of a row is the number of columns that meet it. -/
private theorem rowLen_eq_card {Y : YoungDiagram} (hd : Y.rowLen 0 ≤ d) (i : ℕ) :
    Y.rowLen i = #{p : Fin d | i < Y.colLen p} := by
  have h := (Y.rowLen_anti 0 i (Nat.zero_le _)).trans hd
  simp only [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
  rw [Fin.card_filter_val_lt, min_eq_right h]

/-- The difference of the lengths of the rows `i` and `i + 1` is the number of columns that end at
the row `i`. Here the columns are not empty, and `g` describes their lengths up to order. -/
private theorem card_eq_rowLen_sub {Y : YoungDiagram} (hd : Y.rowLen 0 ≤ d)
    (h0 : ∀ p : Fin d, 0 < Y.colLen p) (σ : Equiv.Perm (Fin d)) {g : Fin d → ℤ} {i j : ℤ}
    (hg : ∀ p : Fin d, (Y.colLen p : ℤ) = i + 1 ↔ g (σ p) = j) :
    (#{p | g p = j} : ℚ) =
      if 0 ≤ i then (Y.rowLen i.toNat : ℚ) - Y.rowLen (i.toNat + 1) else 0 := by
  have h1 : #{p : Fin d | (Y.colLen p : ℤ) = i + 1} = #{p | g p = j} :=
    card_equiv σ fun p ↦ by simp only [mem_filter, mem_univ, true_and, hg]
  rw [← h1]
  split_ifs with hi
  · have h2 : Y.rowLen i.toNat = #{p : Fin d | (Y.colLen p : ℤ) = i + 1} +
        Y.rowLen (i.toNat + 1) := by
      rw [rowLen_eq_card hd, rowLen_eq_card hd, ← card_union_of_disjoint]
      · congr 1
        ext p
        simp only [mem_union, mem_filter, mem_univ, true_and]
        omega
      · exact disjoint_filter.mpr fun p _ h ↦ by omega
    rw [h2, Nat.cast_add, add_sub_cancel_right]
  · rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    intro p _ hp
    have := h0 p
    omega

/-- The number of cells is the sum of the lengths of the columns. -/
private theorem card_eq_sum_colLen {Y : YoungDiagram} (hd : Y.rowLen 0 ≤ d) :
    Y.card = ∑ p : Fin d, Y.colLen p := by
  rw [Fin.sum_univ_eq_sum_range fun p ↦ Y.colLen p]
  simpa only [YoungDiagram.card_transpose, YoungDiagram.rowLen_transpose] using
    YoungDiagram.card_eq_sum_range_rowLen Y.transpose (by simpa using hd)

/-- Each pair of different indices with equal values is counted in one order. -/
private theorem two_mul_card_earlier (g : Fin d → ℤ) :
    2 * ∑ p, #{q | q < p ∧ g q = g p} + d = #{x : Fin d × Fin d | g x.1 = g x.2} := by
  have h1 : #{x : Fin d × Fin d | x.1 < x.2 ∧ g x.1 = g x.2} =
      #{x : Fin d × Fin d | x.2 < x.1 ∧ g x.2 = g x.1} :=
    card_equiv (Equiv.prodComm _ _) fun x ↦ by simp
  have h2 : #{x : Fin d × Fin d | x.2 < x.1 ∧ g x.2 = g x.1} =
      ∑ p, #{q | q < p ∧ g q = g p} := by simp only [card_filter, Fintype.sum_prod_type]
  have h3 : #{x : Fin d × Fin d | x.1 = x.2} = d := by
    simp only [card_filter, Fintype.sum_prod_type]; simp
  have h4 : #{x : Fin d × Fin d | g x.1 = g x.2} =
      #{x : Fin d × Fin d | x.1 < x.2 ∧ g x.1 = g x.2} +
        #{x : Fin d × Fin d | x.2 < x.1 ∧ g x.2 = g x.1} + #{x : Fin d × Fin d | x.1 = x.2} := by
    simp only [card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rcases lt_trichotomy x.1 x.2 with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt, eq_comm]
  omega

/-- Each pair of different values is counted in one order. -/
private theorem two_mul_card_le (g : Fin d → ℤ) :
    2 * #{x : Fin d × Fin d | g x.1 ≤ g x.2} = d ^ 2 + #{x : Fin d × Fin d | g x.1 = g x.2} := by
  have h1 : #{x : Fin d × Fin d | g x.2 ≤ g x.1} = #{x : Fin d × Fin d | g x.1 ≤ g x.2} :=
    card_equiv (Equiv.prodComm _ _) fun x ↦ by simp
  have h2 : ∑ x : Fin d × Fin d, ((if g x.1 ≤ g x.2 then 1 else 0) +
      if g x.2 ≤ g x.1 then 1 else 0) = ∑ x : Fin d × Fin d, (1 + if g x.1 = g x.2 then 1 else 0) :=
    sum_congr rfl fun x _ ↦ by
      rcases lt_trichotomy (g x.1) (g x.2) with h | h | h
      · simp [h.le, h.ne, h.not_ge]
      · simp [h]
      · simp [h.le, h.ne', h.not_ge]
  simp only [sum_add_distrib, ← card_filter, h1] at h2
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_one,
    ← sq] at h2
  omega

end Counting

section Growth

/-- For large `M` the order of `M² i + M a` and `M² j + M b` is that of `i` and `j`. -/
private theorem eventually_stretched_lt {i j : ℤ} (hij : i < j) (a b c : ℤ) :
    ∀ᶠ M : ℕ in atTop, (M : ℤ) ^ 2 * i + M * a + c < M ^ 2 * j + M * b := by
  filter_upwards [eventually_ge_atTop (|a| + |b| + |c| + 1).toNat] with M hM
  have h1 : |a| + |b| + |c| + 1 ≤ M := Int.toNat_le.mp hM
  have h2 := abs_nonneg a
  have h3 := abs_nonneg b
  have h4 := abs_nonneg c
  have h5 : (M : ℤ) * (|a| + |b| + |c| + 1) ≤ M * M := mul_le_mul_of_nonneg_left h1 (by omega)
  have h6 : (M : ℤ) ^ 2 * (i + 1) ≤ M ^ 2 * j := mul_le_mul_of_nonneg_left hij (by positivity)
  have h7 : (M : ℤ) * a ≤ M * |a| := mul_le_mul_of_nonneg_left (le_abs_self a) (by omega)
  have h8 : (M : ℤ) * -|b| ≤ M * b := mul_le_mul_of_nonneg_left (neg_abs_le b) (by omega)
  have h9 : 1 * |c| ≤ M * |c| := mul_le_mul_of_nonneg_right (by omega) h4
  have h10 := le_abs_self c
  linarith

end Growth

namespace EntryLists

variable (D : EntryLists d) (M : ℕ)

/-- The sum of the squares of the sizes of the groups is the number of pairs of equal entries. -/
private theorem sum_mult_sq_eq : ∑ α ∈ D.groups, D.mult α ^ 2 =
    ∑ h, #{x : Fin d × Fin d | D.entry h x.1 = D.entry h x.2} := by
  have h : ∑ h, #{x : Fin d × Fin d | D.entry h x.1 = D.entry h x.2} =
      #{x : Role × Fin d × Fin d | D.entry x.1 x.2.1 = D.entry x.1 x.2.2} := by
    simp only [card_filter, Fintype.sum_prod_type]
  rw [h, card_eq_sum_card_fiberwise (t := D.groups)
    (f := fun x : Role × Fin d × Fin d ↦ (x.1, D.entry x.1 x.2.1)) fun x _ ↦
      mem_coe.mpr (mem_image.mpr ⟨(x.1, x.2.1), mem_univ _, rfl⟩)]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [sq, mult, ← card_product]
  refine card_nbij' (fun y ↦ (α.1, y)) Prod.snd ?_ ?_ (fun _ _ ↦ rfl) ?_
  · rintro ⟨p, q⟩ h
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_ofPred_eq] at h
    simp [h.1, h.2]
  · rintro ⟨r, p, q⟩ h
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h
    obtain ⟨h, rfl⟩ := h
    simp [h]
  · rintro ⟨r, p, q⟩ h
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h
    obtain ⟨h, rfl⟩ := h
    rfl

/-- The sum of all elements of the lists. -/
private theorem two_mul_sum_element (hmult : ∑ α ∈ D.groups, D.mult α ^ 2 = d ^ 2 + 2) :
    2 * ∑ h, ∑ p, D.element M h p = 2 * (M ^ 2 * ∑ h, ∑ p, D.entry h p +
      M * ∑ h, ∑ p, D.shift h (D.entry h p)) - (d ^ 2 + 3 * d + 2) := by
  have h1 := sum_congr (rfl : (univ : Finset Role) = univ) fun h _ ↦
    two_mul_card_earlier (D.entry h)
  rw [← sum_mult_sq_eq, hmult, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    show Fintype.card Role = 3 from rfl, smul_eq_mul] at h1
  zify at h1
  simp only [element, changed, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    show Fintype.card Role = 3 from rfl, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  linarith

/-- If an element of a group is not the largest one, then the coefficient obtained by raising it by
one is zero. -/
private theorem rectangleCoefficient_eq_zero {h : Role} {p q : Fin d} (hq : q < p)
    (hqp : D.entry h q = D.entry h p) :
    rectangleCoefficient (D.bigN M) (D.element M + entryVector h p 1) = 0 := by
  obtain ⟨p', hp'⟩ : ∃ p', D.element M h p' = D.element M h p + 1 := by
    refine (D.exists_element_iff M h _).mpr ⟨p, ?_, ?_⟩
    · obtain ⟨p', h1, h2⟩ := (D.exists_element_iff M h _).mp ⟨p, rfl⟩
      have h3 : #{q | q < p ∧ D.entry h q = D.entry h p} < D.mult (h, D.entry h p) :=
        card_lt_card ((ssubset_iff_of_subset fun q hq ↦ mem_filter.mpr
          ⟨mem_univ q, (mem_filter.mp hq).2.2⟩).mpr ⟨p, by simp, by simp⟩)
      rw [element]; omega
    · have h3 : 0 < #{q | q < p ∧ D.entry h q = D.entry h p} :=
        card_pos.mpr ⟨q, by simp [hq, hqp]⟩
      rw [element]; omega
  have hne : p' ≠ p := by rintro rfl; omega
  rw [rectangleCoefficient, prod_eq_zero (mem_univ h), map_zero]
  refine exponentSchur_eq_zero fun hi ↦ hne (hi ?_)
  simp [entryVector_apply, hp', hne]

/-- If one element of a list with the value `t` is raised by one, then the sum of the coefficients
is the number of changed entries `t + 1`. -/
private theorem sum_rectangleCoefficient (hR : ∀ α, D.raisedCoefficient M α = D.mult α) (h : Role)
    (hinj : ∀ p q, D.changed M h p = D.changed M h q → D.entry h p = D.entry h q) (t : ℤ) :
    ∑ p with D.element M h p = t,
      rectangleCoefficient (D.bigN M) (D.element M + entryVector h p 1) =
        #{q | D.changed M h q = t + 1} := by
  have h1 : ∑ p with D.element M h p = t,
      rectangleCoefficient (D.bigN M) (D.element M + entryVector h p 1) =
        ∑ p with D.changed M h p = t + 1,
          rectangleCoefficient (D.bigN M) (D.element M + entryVector h p 1) := by
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun p _ ↦ ?_
    by_cases hp : ∃ q, q < p ∧ D.entry h q = D.entry h p
    · obtain ⟨q, hq, hqp⟩ := hp
      rw [rectangleCoefficient_eq_zero D M hq hqp, ite_self, ite_self]
    · refine if_congr ?_ rfl rfl
      rw [element, filter_eq_empty_iff.mpr fun q _ hq ↦ hp ⟨q, hq⟩, card_empty]
      omega
  rw [h1]
  by_cases hq : ∃ q, D.changed M h q = t + 1
  · obtain ⟨q, hq⟩ := hq
    have h2 (p) : D.changed M h p = t + 1 ↔ D.entry h p = D.entry h q :=
      ⟨fun hp ↦ hinj p q (hp.trans hq.symm), fun hp ↦ by rw [← hq, changed, changed, hp]⟩
    simp only [h2]
    exact hR (h, D.entry h q)
  · rw [filter_eq_empty_iff.mpr fun p _ hp ↦ hq ⟨p, hp⟩, sum_empty, card_empty, Nat.cast_zero]

private theorem element_lt_changed (h : Role) (p : Fin d) : D.element M h p < D.changed M h p := by
  rw [element]; omega

private theorem changed_sub_le_element (h : Role) (p : Fin d) :
    D.changed M h p - d ≤ D.element M h p := by
  have h1 : #{q | q < p ∧ D.entry h q = D.entry h p} ≤ p :=
    (card_le_card fun q hq ↦ mem_Iio.mpr (mem_filter.mp hq).2.1).trans_eq (Fin.card_Iio p)
  have := p.isLt
  rw [element]
  omega

/-- For large `M` the changed entries that are larger than an element are those of the entries that
are at least the entry of the element. -/
private theorem eventually_element_lt_iff {e : ℕ} (D' : EntryLists e)
    (hs : ∀ h p q, D.entry h p = D'.entry h q →
      D.shift h (D.entry h p) ≤ D'.shift h (D'.entry h q)) :
    ∀ᶠ M : ℕ in atTop, ∀ h p q, D.element M h p < D'.changed M h q ↔
      D.entry h p ≤ D'.entry h q := by
  refine eventually_all.mpr fun h ↦ eventually_all.mpr fun p ↦ eventually_all.mpr fun q ↦ ?_
  rcases lt_trichotomy (D.entry h p) (D'.entry h q) with hpq | hpq | hpq
  · filter_upwards [eventually_stretched_lt hpq (D.shift h (D.entry h p))
      (D'.shift h (D'.entry h q)) 0] with M hM
    have := D.element_lt_changed M h p
    simp only [changed] at this ⊢
    exact iff_of_true (by linarith) hpq.le
  · refine .of_forall fun M ↦ iff_of_true ((D.element_lt_changed M h p).trans_le ?_) hpq.le
    rw [changed, changed, ← hpq]
    have := mul_le_mul_of_nonneg_left (hs h p q hpq) (Int.natCast_nonneg M)
    rw [← hpq] at this
    linarith
  · filter_upwards [eventually_stretched_lt hpq (D'.shift h (D'.entry h q))
      (D.shift h (D.entry h p)) d] with M hM
    have := D.changed_sub_le_element M h p
    simp only [changed] at this ⊢
    exact iff_of_false (by linarith) hpq.not_ge

end EntryLists

section Exponents

/-- A sum over the exponents of the three diagrams. -/
private theorem sum_splitIndex {A : Type*} [AddCommMonoid A] (F : SplitIndex d → A) :
    ∑ p, F p = ∑ p : Fin d, F ⟨.left, p⟩ + ∑ p : Fin d, F ⟨.right, p⟩ +
      (∑ q : Fin d, F ⟨.output, Fin.castAdd d q⟩ + ∑ q : Fin d, F ⟨.output, Fin.natAdd d q⟩) := by
  rw [Fintype.sum_sigma, sum_role]
  exact congrArg _ (Fin.sum_univ_add fun p : Fin (d + d) ↦ F ⟨.output, p⟩)

variable (N : ℤ) (x : Role → Fin d → ℤ)

private theorem joinedExponents_left (p : Fin d) : joinedExponents N x ⟨.left, p⟩ = x .left p := rfl

private theorem joinedExponents_right (p : Fin d) :
    joinedExponents N x ⟨.right, p⟩ = x .right p := rfl

private theorem joinedExponents_castAdd (q : Fin d) :
    joinedExponents N x ⟨.output, Fin.castAdd d q⟩ = N - 1 - x .output q.rev :=
  Fin.append_left _ _ q

private theorem joinedExponents_natAdd (q : Fin d) :
    joinedExponents N x ⟨.output, Fin.natAdd d q⟩ = (q.rev : ℕ) :=
  Fin.append_right _ _ q

variable {N x} in
/-- The lengths of the rows of a changed triple at the exponents count the pairs of an element and a
larger changed entry. -/
private theorem splitWeight_joinedExponents {e M : ℕ} {D : EntryLists e} {S : DiagramTriple}
    (hS : D.IsChangedTriple M S) (hN : N = D.bigN M) (hx : ∀ h p, 0 ≤ x h p)
    (hx' : ∀ p, x .output p < N) (hd : ∀ q, D.changed M .output q + d ≤ N) :
    splitWeight S (joinedExponents N x) =
      ∑ h, (#{y : Fin d × Fin e | x h y.1 < D.changed M h y.2} : ℤ) - 2 * d * e := by
  have h1 {Y : YoungDiagram} (hY : Y.rowLen 0 ≤ e) {i : ℤ} (hi : 0 ≤ i) :
      (Y.rowLen i.toNat : ℤ) = #{q : Fin e | i < Y.colLen q} := by
    rw [rowLen_eq_card hY]
    congr 2
    ext q
    simp only [mem_filter, mem_univ, true_and]
    omega
  have h2 (h : Role) : (#{y : Fin d × Fin e | x h y.1 < D.changed M h y.2} : ℤ) =
      ∑ p, (#{q | x h p < D.changed M h q} : ℤ) := by
    simp only [card_filter, Fintype.sum_prod_type]
    push_cast
    rfl
  have h3 (p : Fin d) : (S.output.rowLen (N - 1 - x .output p).toNat : ℤ) =
      e - #{q | x .output p < D.changed M .output q} := by
    have h4 := card_filter_add_card_filter_not (s := (univ : Finset (Fin e)))
      fun q ↦ x .output p < D.changed M .output q
    have h5 : #{q | ¬ x .output p < D.changed M .output q} =
        #{q : Fin e | N - 1 - x .output p < S.output.colLen q} :=
      card_equiv Fin.revPerm fun q ↦ by
        simp only [mem_filter, mem_univ, true_and, Fin.revPerm_apply, hS.output, Fin.rev_rev, ← hN]
        omega
    rw [card_univ, Fintype.card_fin, h5] at h4
    rw [h1 hS.output_width (by have := hx' p; omega)]
    omega
  have h6 (q : Fin d) : (S.output.rowLen (q.rev : ℕ) : ℤ) = e := by
    rw [rowLen_eq_card hS.output_width, filter_true_of_mem fun p _ ↦ ?_, card_univ,
      Fintype.card_fin]
    have h7 := hS.output p
    have h8 := hd p.rev
    have h9 := q.rev.isLt
    omega
  rw [splitWeight, sum_splitIndex]
  simp only [joinedExponents_castAdd, joinedExponents_natAdd, joinedExponents_left,
    joinedExponents_right, roleSign, DiagramTriple.diagram, h3, h6, Int.toNat_natCast,
    h1 hS.left_width (hx _ _), h1 hS.right_width (hx _ _), hS.left, hS.right]
  rw [sum_rev fun p ↦ -1 * ((e : ℤ) - #{q | x .output p < D.changed M .output q}), sum_role, h2,
    h2, h2]
  simp only [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The signed sum of the exponents. -/
private theorem two_mul_sum_joinedExponents :
    2 * ∑ p, roleSign p.1 * joinedExponents N x p =
      2 * ∑ h, ∑ p, x h p - (2 * d * (N - 1) + d ^ 2 - d) := by
  have h1 : 2 * ∑ q : Fin d, ((q : ℕ) : ℤ) = d ^ 2 - d := by
    rw [Fin.sum_univ_eq_sum_range fun q ↦ (q : ℤ), ← Nat.cast_sum, mul_comm]
    have h2 := sum_range_id_mul_two d
    rcases d with _ | d
    · simp
    · rw [Nat.add_sub_cancel] at h2
      have h3 := congrArg (Nat.cast (R := ℤ)) h2
      push_cast at h3 ⊢
      linarith
  rw [sum_splitIndex]
  simp only [joinedExponents_castAdd, joinedExponents_natAdd, joinedExponents_left,
    joinedExponents_right, roleSign, sum_role]
  rw [sum_rev fun p ↦ -1 * (N - 1 - x .output p), sum_rev fun p : Fin d ↦ -1 * ((p : ℕ) : ℤ)]
  simp only [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

private theorem splitIndex_ext {f g : SplitIndex d → ℤ}
    (h₁ : ∀ q : Fin d, f ⟨.left, q⟩ = g ⟨.left, q⟩)
    (h₂ : ∀ q : Fin d, f ⟨.right, q⟩ = g ⟨.right, q⟩)
    (h₃ : ∀ q, f ⟨.output, Fin.castAdd d q⟩ = g ⟨.output, Fin.castAdd d q⟩)
    (h₄ : ∀ q, f ⟨.output, Fin.natAdd d q⟩ = g ⟨.output, Fin.natAdd d q⟩) : f = g := by
  ext ⟨_ | _ | _, q⟩
  exacts [h₁ q, h₂ q, Fin.addCases h₃ h₄ q]

private theorem splitIndex_inj (p q : Fin d) :
    ((⟨.left, q⟩ : SplitIndex d) = ⟨.left, p⟩ ↔ q = p) ∧
    ((⟨.right, q⟩ : SplitIndex d) = ⟨.right, p⟩ ↔ q = p) ∧
    ((⟨.output, Fin.castAdd d q⟩ : SplitIndex d) = ⟨.output, Fin.castAdd d p⟩ ↔ q = p) ∧
    ((⟨.output, Fin.natAdd d q⟩ : SplitIndex d) = ⟨.output, Fin.natAdd d p⟩ ↔ q = p) ∧
    (⟨.output, Fin.natAdd d q⟩ : SplitIndex d) ≠ ⟨.output, Fin.castAdd d p⟩ := by
  refine ⟨sigma_mk_injective.eq_iff, sigma_mk_injective.eq_iff, sigma_mk_injective.eq_iff.trans
    (Fin.castAdd_injective d d).eq_iff, sigma_mk_injective.eq_iff.trans
      (Fin.natAdd_injective d d).eq_iff, fun h ↦ ?_⟩
  have := congrArg Fin.val (sigma_mk_injective (β := fun r ↦ Fin (splitWidth d r)) h)
  simp only [Fin.val_natAdd, Fin.val_castAdd] at this
  omega

private theorem moveExponent_apply (τ : SplitIndex d → ℤ) {p q : SplitIndex d} (_h : q.1 = p.1)
    (a : ℤ) : moveExponent τ p a q = τ q + if q = p then roleSign p.1 * a else 0 := by
  rw [moveExponent, Pi.add_apply, Pi.single_apply]

private theorem moveExponent_apply_ne (τ : SplitIndex d → ℤ) {p q : SplitIndex d} (h : q.1 ≠ p.1)
    (a : ℤ) : moveExponent τ p a q = τ q := by
  rw [moveExponent, Pi.add_apply, Pi.single_eq_of_ne fun h' ↦ h (congrArg _ h'), add_zero]

/-- A moved exponent of an input is a moved element of its list. -/
private theorem moveExponent_input (p : Fin d) (a : ℤ) :
    moveExponent (joinedExponents N x) ⟨.left, p⟩ a =
      joinedExponents N (x + entryVector .left p a) ∧
    moveExponent (joinedExponents N x) ⟨.right, p⟩ a =
      joinedExponents N (x + entryVector .right p a) := by
  constructor <;> apply splitIndex_ext <;> intro q <;> simp only [moveExponent_apply,
    moveExponent_apply_ne, ne_eq, reduceCtorEq, not_false_eq_true, joinedExponents_left,
    joinedExponents_right, joinedExponents_castAdd, joinedExponents_natAdd, splitIndex_inj,
    Pi.add_apply, entryVector_apply, roleSign, one_mul, true_and, false_and, ite_false, add_zero]

/-- An exponent of the output is lowered if the element of the third list is raised. -/
private theorem moveExponent_output (p : Fin d) (a : ℤ) :
    moveExponent (joinedExponents N x) ⟨.output, Fin.castAdd d p⟩ a =
      joinedExponents N (x + entryVector .output p.rev a) := by
  apply splitIndex_ext <;> intro q <;> simp only [moveExponent_apply, moveExponent_apply_ne,
    ne_eq, reduceCtorEq, not_false_eq_true, joinedExponents_left, joinedExponents_right,
    joinedExponents_castAdd, joinedExponents_natAdd, splitIndex_inj, Pi.add_apply,
    entryVector_apply, roleSign, true_and, false_and, ite_false, add_zero, Fin.rev_inj]
  split_ifs <;> ring

private theorem raisedIndex_input (p : Fin d) :
    raisedIndex (joinedExponents N x) ⟨.left, p⟩ = x .left p ∧
      raisedIndex (joinedExponents N x) ⟨.right, p⟩ = x .right p := by
  simp [raisedIndex, moveExponent_input, joinedExponents_left, joinedExponents_right,
    entryVector_apply]

private theorem raisedIndex_output (p : Fin d) :
    raisedIndex (joinedExponents N x) ⟨.output, Fin.castAdd d p⟩ = N - 2 - x .output p.rev := by
  rw [raisedIndex, moveExponent_output, joinedExponents_castAdd, joinedExponents_castAdd,
    Pi.add_apply, Pi.add_apply, entryVector_apply, ite_eq_left ⟨rfl, rfl⟩]
  omega

/-- No exponent less than `d` of the output can be lowered by one. -/
private theorem splitValue_moveExponent_natAdd (p : Fin d) :
    splitValue (moveExponent (joinedExponents N x) ⟨.output, Fin.natAdd d p⟩ 1) = 0 := by
  let y (q : Fin (d + d)) : ℤ :=
    moveExponent (joinedExponents N x) ⟨.output, Fin.natAdd d p⟩ 1 ⟨.output, q⟩
  have h1 (q : Fin d) : y (Fin.natAdd d q) = (q.rev : ℕ) + if q = p then -1 else 0 := by
    simp only [y, moveExponent_apply, joinedExponents_natAdd, splitIndex_inj, roleSign, mul_one]
  suffices h : exponentSchur y = 0 by
    rw [splitValue]
    split_ifs
    · change (exponentSchur y * _ * _).coeff _ = 0
      rw [h, zero_mul, zero_mul]
      rfl
    · rfl
  by_cases hp : p.val + 1 < d
  · refine exponentSchur_eq_zero fun hi ↦ ?_
    have h3 := @hi (Fin.natAdd d ⟨p + 1, hp⟩) (Fin.natAdd d p) (by
      rw [h1, h1, ite_eq_left rfl, ite_eq_right fun h ↦ by simpa using congrArg Fin.val h]
      simp only [Fin.val_rev]
      omega)
    simpa using congrArg Fin.val h3
  · refine ite_eq_right fun h2 ↦ ?_
    have h3 := h2 (Fin.natAdd d p)
    rw [h1, ite_eq_left rfl, Fin.val_rev] at h3
    omega

end Exponents

section Triples

variable {n l : ℕ} {U : DiagramTriple} {s : Role → ℤ → ℤ}

/-- The entries of the lists are numbered in weakly decreasing order. -/
private theorem antitone_columnLists (h : Role) : Antitone ((columnLists d n U s).entry h) := by
  intro p q hpq
  cases h
  · exact Int.ofNat_le.mpr (U.left.colLen_anti _ _ hpq)
  · exact Int.ofNat_le.mpr (U.right.colLen_anti _ _ hpq)
  · have := U.output.colLen_anti _ _ (Fin.rev_le_rev.mpr hpq)
    simp only [columnLists]
    omega

namespace IsSeparatedTriple

/-- The lists of a separated triple are not empty. -/
theorem pos (hU : IsSeparatedTriple d n l U s) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with rfl | h
  · simpa [EntryLists.groups] using hU.sum_mult
  · exact h

/-- The first row of the output has the maximal length `d`. -/
theorem output_rowLen (hU : IsSeparatedTriple d n l U s) : U.output.rowLen 0 = d := by
  refine le_antisymm (hU.width .output) (Nat.le_of_pred_lt ?_)
  have h1 := (hU.bound .output ⟨0, hU.pos⟩).2
  simp only [columnLists, Fin.val_rev] at h1
  rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen, Nat.pred_eq_sub_one]
  simp only [zero_add] at h1
  omega

/-- The sum of all entries of the lists. -/
private theorem sum_entry (hU : IsSeparatedTriple d n l U s) :
    ∑ h, ∑ p, (columnLists d n U s).entry h p = n * d := by
  have h1 : U.output.card = U.left.card + U.right.card := by
    by_contra h
    exact one_ne_zero (hU.one.symm.trans (LR.coefficient_eq_zero_of_card_ne h))
  rw [card_eq_sum_colLen (Y := U.output) (hU.width .output),
    card_eq_sum_colLen (Y := U.left) (hU.width .left),
    card_eq_sum_colLen (Y := U.right) (hU.width .right)] at h1
  zify at h1
  rw [sum_role]
  simp only [columnLists, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_rev fun p : Fin d ↦ (U.output.colLen p : ℤ), h1]
  ring

/-- For large `M` the elements of the lists are nonnegative and far from `N`. -/
private theorem eventually_bounds (hU : IsSeparatedTriple d n l U s) : ∀ᶠ M : ℕ in atTop, ∀ h p,
    0 ≤ (columnLists d n U s).element M h p ∧
      (columnLists d n U s).changed M h p + 2 * d < (columnLists d n U s).bigN M := by
  refine eventually_all.mpr fun h ↦ eventually_all.mpr fun p ↦ ?_
  have h1 := hU.bound h p
  filter_upwards [eventually_stretched_lt (i := 0) (j := (columnLists d n U s).entry h p) (by omega)
      0 (s h ((columnLists d n U s).entry h p)) d,
    eventually_stretched_lt (i := (columnLists d n U s).entry h p) (j := n) (by omega)
      (s h ((columnLists d n U s).entry h p)) 0 (2 * d)] with M h2 h3
  have h4 := (columnLists d n U s).changed_sub_le_element M h p
  have h5 : (columnLists d n U s).changed M h p = M ^ 2 * (columnLists d n U s).entry h p +
    M * s h ((columnLists d n U s).entry h p) := rfl
  have h6 : (columnLists d n U s).bigN M = M ^ 2 * n := rfl
  constructor <;> linarith

/-- For large `M` the exponents are nonnegative and decreasing for each diagram, and the size of the
output is one more than the sum of the sizes of the inputs. -/
theorem eventually_isNearSplit (hU : IsSeparatedTriple d n l U s) :
    ∀ᶠ M : ℕ in atTop, Even M → IsNearSplit (tripleExponents d n U s M) := by
  filter_upwards [hU.eventually_bounds,
    (columnLists d n U s).eventually_strictAnti_element antitone_columnLists] with M h1 h2 _
  have h3 (p) := (columnLists d n U s).element_lt_changed M .output p
  constructor
  · rintro ⟨_ | _ | _, p⟩
    · exact (h1 .left p).1
    · exact (h1 .right p).1
    · refine Fin.addCases (fun q ↦ ?_) (fun q ↦ ?_) p
      · have := h1 .output q.rev
        have := h3 q.rev
        rw [tripleExponents, joinedExponents_castAdd]
        omega
      · rw [tripleExponents, joinedExponents_natAdd]
        exact Int.natCast_nonneg _
  · rintro (_ | _ | _)
    · exact h2 .left
    · exact h2 .right
    · intro (p : Fin (d + d)) (q : Fin (d + d)) hpq
      induction p using Fin.addCases with
      | left p =>
        induction q using Fin.addCases with
        | left q =>
          have := h2 .output (Fin.rev_lt_rev.mpr (show p < q from hpq))
          simp only [tripleExponents, joinedExponents_castAdd]
          omega
        | right q =>
          have := h1 .output p.rev
          have := h3 p.rev
          have := q.rev.isLt
          simp only [tripleExponents, joinedExponents_castAdd, joinedExponents_natAdd]
          omega
      | right p =>
        induction q using Fin.addCases with
        | left q =>
          have h4 : d + p.val < q.val := hpq
          omega
        | right q =>
          have h4 : d + p.val < d + q.val := hpq
          have := q.isLt
          simp only [tripleExponents, joinedExponents_natAdd, Fin.val_rev]
          omega
  · have h4 := two_mul_sum_joinedExponents ((columnLists d n U s).bigN M)
      ((columnLists d n U s).element M)
    rw [(columnLists d n U s).two_mul_sum_element M hU.sum_mult, hU.sum_entry] at h4
    have h5 : ∑ h, ∑ p, (columnLists d n U s).shift h ((columnLists d n U s).entry h p) = 0 :=
      hU.sum_shift
    have h6 : (columnLists d n U s).bigN M = M ^ 2 * n := rfl
    rw [h5, h6] at h4
    rw [tripleExponents, h6]
    linarith

/-- The complement of a separated triple. -/
theorem complementTriple (hU : IsSeparatedTriple d n l U s) :
    IsSeparatedTriple d (2 * n) l (ContentRule.complementTriple d n n U)
      (columnLists d n U s).dual.shift := by
  have hn (r) (p : Fin d) : (U.diagram r).colLen p < rectangleHeight n n r := by
    cases r
    · have := (hU.bound .left p).2
      simp only [columnLists, rectangleHeight, DiagramTriple.diagram] at this ⊢
      omega
    · have := (hU.bound .right p).2
      simp only [columnLists, rectangleHeight, DiagramTriple.diagram] at this ⊢
      omega
    · have := (hU.bound .output p.rev).1
      simp only [columnLists, rectangleHeight, DiagramTriple.diagram, Fin.rev_rev] at this ⊢
      omega
  have hn' (r) : (U.diagram r).colLen 0 ≤ rectangleHeight n n r := (hn r ⟨0, hU.pos⟩).le
  have hD : columnLists d (2 * n : ℕ) (ContentRule.complementTriple d n n U)
      (columnLists d n U s).dual.shift = (columnLists d n U s).dual := by
    rw [columnLists_dual s hU.width hn']
    push_cast
    rfl
  have hEntry (h p) : (columnLists d n U s).dual.entry h p =
    n - (columnLists d n U s).entry h p.rev := rfl
  constructor
  · rw [coefficient_complementTriple hn' hU.width, hU.one]
  · exact fun r ↦ rowLen_complementTriple_le U r 0
  · intro h p
    have := hU.bound h p.rev
    rw [hD, hEntry]
    push_cast
    omega
  · have h1 (h : Role) (p : Fin d) :
        (columnLists d n U s).dual.shift h ((columnLists d n U s).dual.entry h p) =
          -s h ((columnLists d n U s).entry h p.rev) := by
      rw [hEntry]
      change -s h (n - (n - _)) = _
      rw [sub_sub_cancel]
    simp only [hD, h1, sum_neg_distrib]
    rw [neg_eq_zero, ← hU.sum_shift]
    exact sum_congr rfl fun h _ ↦
      sum_rev fun p ↦ s h ((columnLists d n U s).entry h p)
  · rw [hD, EntryLists.sum_mult_sq_eq, ← hU.sum_mult, EntryLists.sum_mult_sq_eq]
    refine sum_congr rfl fun h _ ↦
      card_equiv (Fin.revPerm.prodCongr Fin.revPerm) fun x ↦ ?_
    simp [hEntry]
  · exact hU.flexible.complementTriple hU.width hn
  · filter_upwards [hU.generic] with M hM hM2 k hk hkd S hS h0
    have h1 (h : Role) (p : Fin d) : (columnLists d n U s).dual.changed M h p =
        (columnLists d n U s).bigN M - (columnLists d n U s).changed M h p.rev := by
      rw [EntryLists.changed, hEntry]
      change _ + (M : ℤ) * -s h (n - (n - _)) = M ^ 2 * n - (_ + M * s h _)
      rw [sub_sub_cancel]
      ring
    refine hM hM2 k hk hkd (fun h ↦ (S h).map Fin.revPerm.toEmbedding)
      (fun h ↦ (card_map _).trans (hS h)) ?_
    rw [hD] at h0
    simp only [h1, sum_sub_distrib, sum_const, hS, card_univ, show Fintype.card Role = 3 from rfl,
      nsmul_eq_mul] at h0
    have h2 : (columnLists d n U s).dual.bigN M = 2 * (columnLists d n U s).bigN M := by
      change (M : ℤ) ^ 2 * (2 * n) = 2 * (M ^ 2 * n)
      ring
    rw [h2] at h0
    simp only [sum_map, Equiv.coe_toEmbedding, Fin.revPerm_apply]
    push_cast at h0
    linarith

/-- The signed sum of the lengths of the rows of a second triple with larger or equal changed
entries at the common values. -/
private theorem eventually_splitWeight_eq (hU : IsSeparatedTriple d n l U s) {e : ℕ}
    (D : EntryLists e) (hn : D.n = n) (hD : ∀ q, D.entry .output q < n)
    (hs : ∀ h p q, (columnLists d n U s).entry h p = D.entry h q →
      s h ((columnLists d n U s).entry h p) ≤ D.shift h (D.entry h q)) :
    ∀ᶠ M : ℕ in atTop, ∀ S, D.IsChangedTriple M S →
      splitWeight S (tripleExponents d n U s M) = ∑ h, (#{y : Fin d × Fin e |
        (columnLists d n U s).entry h y.1 ≤ D.entry h y.2} : ℤ) - 2 * d * e := by
  filter_upwards [hU.eventually_bounds, (columnLists d n U s).eventually_element_lt_iff D hs,
    eventually_all.mpr fun q ↦
      eventually_stretched_lt (hD q) (D.shift .output (D.entry .output q)) 0 d] with M h1 h2 h3 S hS
  have hN : (columnLists d n U s).bigN M = D.bigN M := by
    rw [EntryLists.bigN, EntryLists.bigN, hn]
    rfl
  rw [tripleExponents, splitWeight_joinedExponents hS hN (fun h p ↦ (h1 h p).1) (fun p ↦ ?_)
    fun q ↦ ?_]
  · simp only [h2]
  · have := (columnLists d n U s).element_lt_changed M .output p
    have := (h1 .output p).2
    omega
  · have := h3 q
    rw [hN, EntryLists.bigN, EntryLists.changed, hn]
    linarith

/-- For large `M`, the signed sum of the lengths of the rows of the changed triple at its own
exponents is one. -/
theorem eventually_splitWeight (hU : IsSeparatedTriple d n l U s) :
    ∀ᶠ M : ℕ in atTop, Even M → ∀ S, (columnLists d n U s).IsChangedTriple M S →
      splitWeight S (tripleExponents d n U s M) = 1 := by
  filter_upwards [hU.eventually_splitWeight_eq (columnLists d n U s) rfl
    (fun q ↦ by have := hU.bound .output q; omega) fun h p q hpq ↦ (congrArg (s h) hpq).le]
    with M hM _ S hS
  have h1 := sum_congr (rfl : (univ : Finset Role) = univ) fun h _ ↦
    two_mul_card_le ((columnLists d n U s).entry h)
  rw [sum_add_distrib, ← EntryLists.sum_mult_sq_eq, hU.sum_mult, ← mul_sum, sum_const, card_univ,
    show Fintype.card Role = 3 from rfl, smul_eq_mul] at h1
  zify at h1
  rw [hM S hS]
  linarith

/-- For large `M`, the signed sum of the lengths of the rows of the changed triple of `V` at the
exponents of `U` is the value of the form `E`, which is assumed to be zero. -/
theorem eventually_splitWeight_other {e : ℕ} {V : DiagramTriple}
    {s' : Role → ℤ → ℤ} (hU : IsSeparatedTriple d n l U s) (he : ∀ r, (V.diagram r).rowLen 0 ≤ e)
    (hV : ∀ h p, 2 * l + 3 < (columnLists e n V s').entry h p ∧
      (columnLists e n V s').entry h p < n - 2 * l - 3)
    (hs : ∀ h p q, (columnLists d n U s).entry h p = (columnLists e n V s').entry h q →
      s h ((columnLists d n U s).entry h p) < s' h ((columnLists e n V s').entry h q))
    {N : ℕ} (hNU : ∀ r, (U.diagram r).colLen 0 ≤ N) (hNV : ∀ r, (V.diagram r).colLen 0 ≤ N)
    (hUV : rowForm (rowPosition (N := N)) ℤ (fun p ↦ (U.diagram p.1).rowLen p.2)
      (fun p ↦ (V.diagram p.1).rowLen p.2) = 0) :
    ∀ᶠ M : ℕ in atTop, Even M → ∀ S, (columnLists e n V s').IsChangedTriple M S →
      splitWeight S (tripleExponents d n U s M) = 0 := by
  have he' : V.output.rowLen 0 = e := by
    refine le_antisymm (he .output) (Nat.le_of_not_lt fun h ↦ ?_)
    have h1 := (hV .output ⟨0, by omega⟩).2
    have h2 : V.output.colLen (e - 1) = 0 := by
      by_contra h0
      have := YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero h0))
      omega
    simp only [columnLists, Fin.val_rev, zero_add, h2] at h1
    omega
  filter_upwards [hU.eventually_splitWeight_eq (columnLists e n V s') rfl
    (fun q ↦ by have := hV .output q; omega) fun h p q hpq ↦ (hs h p q hpq).le]
    with M hM _ S hS
  rw [rowForm_rowLen_eq hU.output_rowLen he' hU.width he hNU hNV n s s'] at hUV
  have h1 : #{x : Role × Fin d × Fin e |
      (columnLists e n V s').entry x.1 x.2.2 < (columnLists d n U s).entry x.1 x.2.1} =
        ∑ h, #{y : Fin d × Fin e |
          (columnLists e n V s').entry h y.2 < (columnLists d n U s).entry h y.1} := by
    simp only [card_filter, Fintype.sum_prod_type]
  have h2 (h : Role) : #{y : Fin d × Fin e | (columnLists d n U s).entry h y.1 ≤
      (columnLists e n V s').entry h y.2} + #{y : Fin d × Fin e |
        (columnLists e n V s').entry h y.2 < (columnLists d n U s).entry h y.1} = d * e := by
    simpa only [not_le, card_univ, Fintype.card_prod, Fintype.card_fin] using
      card_filter_add_card_filter_not (s := (univ : Finset (Fin d × Fin e))) fun y ↦
        (columnLists d n U s).entry h y.1 ≤ (columnLists e n V s').entry h y.2
  have h3 := sum_congr (rfl : (univ : Finset Role) = univ) fun h _ ↦ h2 h
  rw [sum_add_distrib, ← h1, sum_const, card_univ, show Fintype.card Role = 3 from rfl,
    smul_eq_mul] at h3
  zify at h3
  rw [hM S hS]
  linarith

/-- For large `M`, raising one exponent of an input or lowering one of the output by one gives the
differences of the lengths of consecutive rows of the changed triple as sums of coefficients. -/
theorem eventually_sum_splitValue (hU : IsSeparatedTriple d n l U s)
    (hRect : ∀ {n : ℤ}, 2 * d ≤ n → ∀ {x : Role → Fin d → ℤ},
      (∀ p, 0 ≤ x .output p ∧ x .output p ≤ n - 1 - d) →
        splitValue (joinedExponents n x) = rectangleCoefficient n x)
    (hStretch : ∀ᶠ M : ℕ in atTop, Even M → ∃ S : DiagramTriple,
      (columnLists d n U s).IsChangedTriple M S ∧ LR.coefficient S.left S.right S.output = 1) :
    ∀ᶠ M : ℕ in atTop, Even M → ∀ S, (columnLists d n U s).IsChangedTriple M S →
      ∀ (r : Role) (i : ℤ),
        ∑ p : SplitIndex d with p.1 = r ∧ raisedIndex (tripleExponents d n U s M) p = i,
          splitValue (moveExponent (tripleExponents d n U s M) p 1) =
        if 0 ≤ i then ((S.diagram r).rowLen i.toNat : ℚ) - (S.diagram r).rowLen (i.toNat + 1)
        else 0 := by
  filter_upwards [hU.eventually_bounds,
    (columnLists d n U s).eventually_element_lt_iff (columnLists d n U s)
      fun h p q hpq ↦ (congrArg (s h) hpq).le,
    (columnLists d n U s).eventually_coefficients_eq (l := l) antitone_columnLists
      (fun h p ↦ by have := hU.bound h p; exact ⟨by omega, by change _ < (n : ℤ) - l; omega⟩)
      hU.sum_mult hU.generic hStretch] with M h1 h2 h3 hM S hS r i
  have hlt := (columnLists d n U s).element_lt_changed M
  have hval (h : Role) (p : Fin d) :
      splitValue (joinedExponents ((columnLists d n U s).bigN M)
        ((columnLists d n U s).element M + entryVector h p 1)) =
          rectangleCoefficient ((columnLists d n U s).bigN M)
            ((columnLists d n U s).element M + entryVector h p 1) := by
    refine hRect ?_ fun q ↦ ?_
    · have := h1 h p
      have := hlt h p
      omega
    · have := h1 .output q
      have := hlt .output q
      have := hU.pos
      simp only [Pi.add_apply, entryVector_apply]
      split_ifs <;> omega
  have hcoeff (h : Role) := (columnLists d n U s).sum_rectangleCoefficient M (h3 hM).1 h
    fun p q hpq ↦ le_antisymm ((h2 h p q).mp (hpq ▸ hlt h p)) ((h2 h q p).mp (hpq ▸ hlt h q))
  have hpos (h : Role) (p : Fin d) := (h1 h p).1.trans_lt (hlt h p)
  rw [sum_filter, sum_splitIndex]
  cases r
  · simp only [true_and, reduceCtorEq, false_and, ite_false, sum_const_zero, add_zero,
      tripleExponents, raisedIndex_input, moveExponent_input, hval]
    rw [← sum_filter, hcoeff]
    refine card_eq_rowLen_sub hS.left_width (fun p ↦ ?_) (.refl _) fun p ↦ by rw [hS.left]; rfl
    exact_mod_cast (hpos .left p).trans_eq (hS.left p).symm
  · simp only [true_and, reduceCtorEq, false_and, ite_false, sum_const_zero, add_zero, zero_add,
      tripleExponents, raisedIndex_input, moveExponent_input, hval]
    rw [← sum_filter, hcoeff]
    refine card_eq_rowLen_sub hS.right_width (fun p ↦ ?_) (.refl _) fun p ↦ by rw [hS.right]; rfl
    exact_mod_cast (hpos .right p).trans_eq (hS.right p).symm
  · simp only [true_and, reduceCtorEq, false_and, ite_false, sum_const_zero, add_zero, zero_add,
      splitValue_moveExponent_natAdd, ite_self, tripleExponents, raisedIndex_output,
      moveExponent_output, hval]
    rw [sum_rev fun p ↦ if (columnLists d n U s).bigN M - 2 - (columnLists d n U s).element M
      .output p = i then rectangleCoefficient ((columnLists d n U s).bigN M)
        ((columnLists d n U s).element M + entryVector .output p 1) else 0, ← sum_filter]
    have h4 (p : Fin d) : (columnLists d n U s).bigN M - 2 - (columnLists d n U s).element M
        .output p = i ↔ (columnLists d n U s).element M .output p =
          (columnLists d n U s).bigN M - 2 - i := by omega
    simp only [h4]
    rw [hcoeff]
    refine card_eq_rowLen_sub hS.output_width (fun p ↦ ?_) Fin.revPerm fun p ↦ ?_
    · have := hS.output p
      have := (h1 .output p.rev).2
      omega
    · rw [hS.output, Fin.revPerm_apply]
      omega

end IsSeparatedTriple

end Triples

end QtSelection.ContentRule
