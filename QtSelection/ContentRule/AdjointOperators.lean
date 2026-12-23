import QtSelection.ContentRule.OperatorFormula
import QtSelection.ContentRule.ResidualArc

/-!
# The adjoint of the operator of a separated triple

A separated triple and its complement in rectangles have operators on the vectors on the rows. We
prove that the reflection of the rows turns the operator of the complement into the adjoint of the
operator of the triple for the form `E` on framed vectors.

The form `E` of a vector and an image is a sum over the pairs of groups of the three lists plus a
sum over the elements of the lists. For the complement the entries `i` are replaced by `n - i`, and
the reflection exchanges the rows `b` and `b - l - 1` for every column length `b`. So the two sums
agree with those for the triple with the two vectors exchanged, since the coefficients for a pair
of groups are equal to those for the exchanged pair of groups of the complement.
-/

noncomputable section

namespace QtSelection.ContentRule

open Finset Filter

variable {d N : ℕ}

section Reflection

private theorem extendRow_natCast (z : Role × Fin N → ℂ) (r : Role) {i : ℕ} (h : i < N) :
    extendRow z r i = z (r, ⟨i, h⟩) := dite_eq_left ⟨Int.natCast_nonneg _, h⟩

private theorem extendRow_reflectRows {n l : ℕ} (hN : 2 * n ≤ N) (w : Role × Fin N → ℂ) (r : Role)
    {i i' : ℤ} (hi : 0 ≤ i) (hi' : 0 ≤ i') (h : i + i' + l + 1 = rectangleHeight n n r) :
    extendRow (reflectRows n l N w) r i = extendRow w .output 0 - extendRow w r i' := by
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  obtain ⟨i', rfl⟩ := Int.eq_ofNat_of_zero_le hi'
  have h₁ : rectangleHeight n n r ≤ N := by
    refine le_trans ?_ hN
    cases r <;> dsimp only [rectangleHeight] <;> omega
  have h₂ := extendRow_natCast w .output (i := 0) (by omega)
  rw [Nat.cast_zero] at h₂
  rw [extendRow_natCast _ _ (by omega), extendRow_natCast _ _ (by omega), h₂]
  simp only [reflectRows, LinearMap.coe_mk, AddHom.coe_mk]
  rw [dite_eq_left ⟨by omega, h₁⟩]
  congr 3
  exact Fin.ext (by dsimp only; omega)

/-- The reflection preserves the first value of a framed vector. -/
private theorem extendRow_reflectRows_zero {n l : ℕ} (hN : 2 * n ≤ N) (hl : l + 1 < n)
    {w : Role × Fin N → ℂ} (hw : w ∈ framedVectors n l N) :
    extendRow (reflectRows n l N w) .output 0 = extendRow w .output 0 := by
  have h : ((rectangleHeight n n .output : ℕ) : ℤ) = 2 * n := by
    dsimp only [rectangleHeight]; omega
  have h₁ : extendRow w .output (2 * n - l - 1) = 0 := by
    unfold extendRow
    split_ifs with hi
    · exact hw.2 .output _ (by dsimp only; omega)
    · rfl
  rw [extendRow_reflectRows hN w .output (i' := 2 * n - l - 1) le_rfl (by omega) (by omega), h₁,
    sub_zero]

private theorem sum_reflect_input {V W V' W' : ℕ → ℂ} {m : ℕ} {u u' : ℂ}
    (hV : ∀ j ≤ m, V' j = u' - V (m - j)) (hW : ∀ j ≤ m, W' j = u - W (m - j)) :
    W' m * (V' m - V' 0) + ∑ j ∈ range m, W' (j + 1) * (V' j - V' (j + 1)) =
      V m * (W m - W 0) + ∑ j ∈ range m, V (j + 1) * (W j - W (j + 1)) := by
  have h₁ : ∑ j ∈ range m, W' (j + 1) * (V' j - V' (j + 1)) =
      ∑ j ∈ range m, (u - W j) * (V j - V (j + 1)) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj := mem_range.mp hj
    rw [hW _ (by omega), hV _ (by omega), hV _ (by omega), show m - (m - 1 - j + 1) = j by omega,
      show m - (m - 1 - j) = j + 1 by omega]
    ring
  have h₂ := sum_range_sub (fun j ↦ u * V j - V j * W j) m
  have h₃ : ∑ j ∈ range m, (u - W j) * (V j - V (j + 1)) -
      ∑ j ∈ range m, V (j + 1) * (W j - W (j + 1)) =
        -∑ j ∈ range m, ((u * V (j + 1) - V (j + 1) * W (j + 1)) - (u * V j - V j * W j)) := by
    rw [← sum_sub_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [h₁, hW m le_rfl, hV m le_rfl, hV 0 (Nat.zero_le _), Nat.sub_self, Nat.sub_zero]
  linear_combination h₃ - h₂

private theorem sum_reflect_output {V W V' W' : ℕ → ℂ} {m : ℕ} {u u' : ℂ}
    (hV : ∀ j ≤ m, V' j = u' - V (m - j)) (hW : ∀ j ≤ m, W' j = u - W (m - j)) :
    W' 0 * (V' 0 - V' m) - ∑ j ∈ range m, W' j * (V' j - V' (j + 1)) =
      V 0 * (W 0 - W m) - ∑ j ∈ range m, V j * (W j - W (j + 1)) := by
  have h₁ : ∑ j ∈ range m, W' j * (V' j - V' (j + 1)) =
      ∑ j ∈ range m, (u - W (j + 1)) * (V j - V (j + 1)) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj := mem_range.mp hj
    rw [hW _ (by omega), hV _ (by omega), hV _ (by omega), show m - (m - 1 - j + 1) = j by omega,
      show m - (m - 1 - j) = j + 1 by omega]
    ring
  have h₂ := sum_range_sub (fun j ↦ u * V j - V j * W j) m
  have h₃ : ∑ j ∈ range m, (u - W (j + 1)) * (V j - V (j + 1)) -
      ∑ j ∈ range m, V j * (W j - W (j + 1)) =
        -∑ j ∈ range m, ((u * V (j + 1) - V (j + 1) * W (j + 1)) - (u * V j - V j * W j)) := by
    rw [← sum_sub_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [h₁, hW 0 (Nat.zero_le _), hV m le_rfl, hV 0 (Nat.zero_le _), Nat.sub_self, Nat.sub_zero]
  linear_combination -h₃ + h₂

end Reflection

namespace EntryLists

section Dual

variable {D : EntryLists d} {n l M : ℕ}

private theorem sum_groups_dual (D : EntryLists d) {A : Type*} [AddCommMonoid A]
    (F : Role × ℤ → A) : ∑ α ∈ D.dual.groups, F α = ∑ α ∈ D.groups, F (D.dualGroup α) := by
  have h : D.dual.groups = D.groups.image D.dualGroup := by
    ext α
    simp only [groups, mem_image, mem_univ, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨⟨h, p⟩, rfl⟩
      exact ⟨(h, p.rev), rfl⟩
    · rintro ⟨⟨h, p⟩, rfl⟩
      exact ⟨(h, p.rev), by simp [dual, dualGroup]⟩
  rw [h, sum_image]
  rintro ⟨h, i⟩ _ ⟨h', i'⟩ _ hh
  simp only [dualGroup, Prod.mk.injEq] at hh ⊢
  exact ⟨hh.1, by omega⟩

private theorem sum_mult_dual (D : EntryLists d) :
    ∑ α ∈ D.dual.groups, D.dual.mult α ^ 2 = ∑ α ∈ D.groups, D.mult α ^ 2 := by
  rw [sum_groups_dual]
  refine sum_congr rfl fun α _ ↦ congrArg (· ^ 2) (card_equiv Fin.revPerm fun p ↦ ?_)
  simp [dual, dualGroup]

private theorem changed_dual (h : Role) (p : Fin d) :
    D.dual.changed M h p = D.bigN M - D.changed M h p.rev := by
  simp only [changed, dual, bigN, sub_sub_cancel]
  ring

private theorem bigN_dual : D.dual.bigN M = 2 * D.bigN M := by
  simp only [bigN, dual]; ring

private theorem antitone_dual (hD : ∀ h, Antitone (D.entry h)) (h : Role) :
    Antitone (D.dual.entry h) :=
  fun _ _ hpq ↦ sub_le_sub_left (hD h (Fin.rev_le_rev.mpr hpq)) _

private theorem sum_changed_dual_ne {k : ℕ} (S : Role → Finset (Fin d)) (hS : ∀ h, #(S h) = k)
    (h : ∑ h, ∑ p ∈ (S h).map Fin.revPerm.toEmbedding, D.changed M h p ≠ k * D.bigN M) :
    ∑ h, ∑ p ∈ S h, D.dual.changed M h p ≠ k * D.dual.bigN M := by
  intro h'
  refine h ?_
  have h₁ : ∑ h : Role, (k : ℤ) * D.bigN M = 3 * (k * D.bigN M) := by
    rw [sum_const, nsmul_eq_mul]; rfl
  simp only [changed_dual, sum_sub_distrib, sum_const, hS, nsmul_eq_mul, h₁, bigN_dual] at h'
  simp only [sum_map, Equiv.coe_toEmbedding, Fin.revPerm_apply]
  linarith

namespace IsLarge

private theorem dual (hD : D.IsLarge l M N) (hN : 2 * D.n ≤ N) : D.dual.IsLarge l M N where
  sq := hD.sq
  pos := hD.pos
  small h p := by
    have := hD.small h p.rev
    simpa only [EntryLists.dual, sub_sub_cancel, mul_neg, abs_neg] using this
  lower h p := by
    have := hD.upper h p.rev
    simp only [EntryLists.dual]
    omega
  upper h p := by
    have h₁ := hD.lower h p.rev
    have h₂ := hD.upper h p.rev
    simp only [EntryLists.dual]
    omega
  le := hN
  width := by
    have := hD.width
    rw [bigN_dual]
    omega

/-- The complements of the changed diagrams have the changed lists of the complements. -/
private theorem exists_isChangedTriple_dual (hD : D.IsLarge l M N) (hd : 0 < d) (hn : D.n = n)
    (h : ∃ S, D.IsChangedTriple M S ∧ LR.coefficient S.left S.right S.output = 1) :
    ∃ S, D.dual.IsChangedTriple M S ∧ LR.coefficient S.left S.right S.output = 1 := by
  obtain ⟨S, hS, hOne⟩ := h
  have hm : D.bigN M = (M ^ 2 * n : ℕ) := by rw [bigN, hn]; push_cast; ring
  set m := M ^ 2 * n
  have hc (h : Role) (p : Fin d) : 0 ≤ D.changed M h p ∧ D.changed M h p ≤ m := by
    have h₁ := hD.changed_bounds h p
    have h₂ := hD.sq
    have h₃ : (M : ℤ) ^ 2 * 1 ≤ M ^ 2 * D.entry h p :=
      mul_le_mul_of_nonneg_left (by have := hD.lower h p; omega) (by positivity)
    have h₄ : (M : ℤ) ^ 2 * (D.entry h p + 1) ≤ D.bigN M :=
      mul_le_mul_of_nonneg_left (by have := hD.upper h p; omega) (by positivity)
    rw [mul_add_one, hm] at h₄
    omega
  have hw (r : Role) : (S.diagram r).rowLen 0 ≤ d := by
    cases r
    exacts [hS.left_width, hS.right_width, hS.output_width]
  have hcol (r : Role) (p : Fin d) : (S.diagram r).colLen p ≤ rectangleHeight m m r := by
    cases r <;> dsimp only [rectangleHeight, DiagramTriple.diagram]
    · have h₁ := hS.left p
      have h₂ := hc .left p
      omega
    · have h₁ := hS.right p
      have h₂ := hc .right p
      omega
    · have h₁ := hS.output p
      have h₂ := hc .output p.rev
      omega
  have key (r : Role) (p : Fin d) : (((complementTriple d m m S).diagram r).colLen p : ℤ) =
      rectangleHeight m m r - (S.diagram r).colLen p.rev := by
    rw [colLen_complementTriple _ r p.isLt, ← Nat.cast_sub (hcol r p.rev), Fin.val_rev]
    congr 3
    omega
  refine ⟨complementTriple d m m S, ⟨rowLen_complementTriple_le S .left 0,
    rowLen_complementTriple_le S .right 0, rowLen_complementTriple_le S .output 0, fun p ↦ ?_,
    fun p ↦ ?_, fun p ↦ ?_⟩, (coefficient_complementTriple (fun r ↦ hcol r ⟨0, hd⟩) hw).trans hOne⟩
  · rw [changed_dual, ← hS.left, hm]
    exact key .left p
  · rw [changed_dual, ← hS.right, hm]
    exact key .right p
  · refine (key .output p).trans ?_
    have h₁ := hS.output p.rev
    rw [Fin.rev_rev, hm] at h₁
    rw [changed_dual, bigN_dual, Fin.rev_rev, hm]
    dsimp only [rectangleHeight, DiagramTriple.diagram]
    push_cast
    omega

variable (hD : D.IsLarge l M N) (hn : D.n = n) (hN : 2 * n ≤ N)
include hD hn hN

private theorem raisedValue_dual (w : Role × Fin N → ℂ) {α : Role × ℤ} (hα : α ∈ D.groups) :
    D.dual.raisedValue l (reflectRows n l N w) (D.dualGroup α) =
      extendRow w .output 0 - D.loweredValue l w α := by
  obtain ⟨⟨h, p⟩, -, rfl⟩ := mem_image.mp hα
  have h₁ := hD.lower h p
  have h₂ := hD.upper h p
  refine extendRow_reflectRows hN w h ?_ ?_ ?_ <;>
  cases h <;> simp [startRow, EntryLists.dual, dualGroup, rectangleHeight] <;> omega

private theorem loweredValue_dual (w : Role × Fin N → ℂ) {α : Role × ℤ} (hα : α ∈ D.groups) :
    D.dual.loweredValue l (reflectRows n l N w) (D.dualGroup α) =
      extendRow w .output 0 - D.raisedValue l w α := by
  obtain ⟨⟨h, p⟩, -, rfl⟩ := mem_image.mp hα
  have h₁ := hD.lower h p
  have h₂ := hD.upper h p
  refine extendRow_reflectRows hN w h ?_ ?_ ?_ <;>
  cases h <;> simp [startRow, EntryLists.dual, dualGroup, rectangleHeight] <;> omega

/-- The sums over the pairs of groups agree. -/
private theorem pairSum_dual (hl : l + 1 < n)
    (hMoved : ∀ α β, D.dual.movedCoefficient l M (D.dualGroup β) (D.dualGroup α) =
      D.movedCoefficient l M α β) {v : Role × Fin N → ℂ} (hv : v ∈ framedVectors n l N)
    (w : Role × Fin N → ℂ) :
    D.dual.pairSum l M (reflectRows n l N w) (reflectRows n l N v) = D.pairSum l M v w := by
  simp only [pairSum, sum_groups_dual]
  rw [sum_comm]
  refine sum_congr rfl fun α hα ↦ sum_congr rfl fun β hβ ↦ ?_
  rw [hD.raisedValue_dual hn hN w hβ, hD.loweredValue_dual hn hN v hα, hMoved,
    extendRow_reflectRows_zero hN hl hv]
  simp only [dualGroup]
  ring

omit hD hn hN in
private theorem elementTerm_output (D : EntryLists d) (l : ℕ) (v w : Role × Fin N → ℂ)
    {α : Role × ℤ} (h : α.1 = .output) : D.elementTerm l v w α =
      let V := fun (x : Role × Fin N → ℂ) (j : ℕ) ↦ extendRow x α.1 (D.startRow l α + j)
      V v 0 * (V w 0 - V w (l + 1)) - ∑ j ∈ range (l + 1), V v j * (V w j - V w (j + 1)) := by
  simp only [elementTerm, raisedValue, loweredValue, nextValue, rowDrop, h, ite_true, roleSign,
    Nat.cast_zero, Nat.cast_add, Nat.cast_one, add_assoc]
  push_cast
  ring

omit hD hn hN in
private theorem elementTerm_input (D : EntryLists d) (l : ℕ) (v w : Role × Fin N → ℂ)
    {α : Role × ℤ} (h : α.1 ≠ .output) : D.elementTerm l v w α =
      let V := fun (x : Role × Fin N → ℂ) (j : ℕ) ↦ extendRow x α.1 (D.startRow l α + j)
      V v (l + 1) * (V w (l + 1) - V w 0) +
        ∑ j ∈ range (l + 1), V v (j + 1) * (V w j - V w (j + 1)) := by
  have hσ : (roleSign α.1 : ℂ) = 1 := by cases hα : α.1 <;> simp_all [roleSign]
  simp only [elementTerm, raisedValue, loweredValue, nextValue, rowDrop, h, ite_false, hσ,
    Nat.cast_zero, Nat.cast_add, Nat.cast_one, add_assoc, one_mul]

/-- The other terms agree. -/
private theorem elementTerm_dual (v w : Role × Fin N → ℂ) (h : Role) (p : Fin d) :
    D.dual.elementTerm l (reflectRows n l N w) (reflectRows n l N v)
      (D.dualGroup (h, D.entry h p)) = D.elementTerm l v w (h, D.entry h p) := by
  have h₁ := hD.lower h p
  have h₂ := hD.upper h p
  set a := D.startRow l (h, D.entry h p) with ha
  set a' := D.dual.startRow l (D.dualGroup (h, D.entry h p)) with ha'
  have h₃ : 0 ≤ a ∧ 0 ≤ a' ∧ a + a' + 2 * l + 2 = rectangleHeight n n h := by
    cases h <;> simp [ha, ha', startRow, EntryLists.dual, dualGroup, rectangleHeight] <;> omega
  have key (x : Role × Fin N → ℂ) (j : ℕ) (hj : j ≤ l + 1) :
      extendRow (reflectRows n l N x) h (a' + j) =
        extendRow x .output 0 - extendRow x h (a + (l + 1 - j : ℕ)) :=
    extendRow_reflectRows hN x h (by omega) (by omega) (by omega)
  by_cases hh : h = .output
  · rw [elementTerm_output D l v w hh, elementTerm_output D.dual l _ _ hh]
    exact sum_reflect_output (V := fun j ↦ extendRow v h (a + j))
      (W := fun j ↦ extendRow w h (a + j)) (key v) (key w)
  · rw [elementTerm_input D l v w hh, elementTerm_input D.dual l _ _ hh]
    exact sum_reflect_input (V := fun j ↦ extendRow v h (a + j))
      (W := fun j ↦ extendRow w h (a + j)) (key v) (key w)

private theorem sum_elementTerm_dual (v w : Role × Fin N → ℂ) :
    ∑ h, ∑ p, D.dual.elementTerm l (reflectRows n l N w) (reflectRows n l N v)
      (h, D.dual.entry h p) = ∑ h, ∑ p, D.elementTerm l v w (h, D.entry h p) := by
  refine sum_congr rfl fun h _ ↦ ?_
  rw [← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← hD.elementTerm_dual hn hN v w h p]
  simp [EntryLists.dual, dualGroup]

end IsLarge

private theorem eventually_isLarge (hd : 0 < d)
    (hbound : ∀ h p, l + 1 < D.entry h p ∧ D.entry h p + l + 1 < D.n) (hn : D.n ≤ N) :
    ∀ᶠ M : ℕ in atTop, Even M → D.IsLarge l M N := by
  let Z : ℤ := ∑ h, ∑ p, |D.shift h (D.entry h p)|
  have hZ (h p) : |D.shift h (D.entry h p)| ≤ Z :=
    (single_le_sum (f := fun p ↦ |D.shift h (D.entry h p)|) (fun _ _ ↦ abs_nonneg _)
      (mem_univ p)).trans (single_le_sum (f := fun h ↦ ∑ p, |D.shift h (D.entry h p)|)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ h))
  have hZ₀ : 0 ≤ Z := (abs_nonneg _).trans (hZ .left ⟨0, hd⟩)
  filter_upwards [eventually_ge_atTop (4 * (Z + d + 3)).toNat] with M hM hEven
  have h₁ : 4 * (Z + d + 3) ≤ M := Int.toNat_le.mp hM
  have h₂ : (M : ℤ) ^ 2 = 4 * (M ^ 2 / 4 : ℕ) := by
    obtain ⟨m, rfl⟩ := hEven
    have : (m + m) ^ 2 = 4 * m ^ 2 := by ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    push_cast
    ring
  have h₃ : 4 * (Z + d + 3) * M ≤ (M : ℤ) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg M)
  have h₄ : (d + 3 : ℤ) * 1 ≤ (d + 3) * M := mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h₅ : 0 ≤ Z * M := by positivity
  have h₆ : (M : ℤ) ^ 2 * 1 ≤ D.bigN M :=
    mul_le_mul_of_nonneg_left (by have := hbound .left ⟨0, hd⟩; omega) (by positivity)
  refine ⟨h₂, ?_, fun h p ↦ ?_, fun h p ↦ (hbound h p).1, fun h p ↦ (hbound h p).2, hn, ?_⟩
  · have : (0 : ℤ) < (M ^ 2 / 4 : ℕ) := by linarith
    exact_mod_cast this
  · rw [abs_mul, Nat.abs_cast]
    have := mul_le_mul_of_nonneg_left (hZ h p) (Int.natCast_nonneg M)
    linarith
  · linarith

end Dual

end EntryLists

section Main

variable {n l : ℕ} {U : DiagramTriple} {s : Role → ℤ → ℤ}

private theorem antitone_columnLists (d : ℕ) (n : ℤ) (U : DiagramTriple) (s : Role → ℤ → ℤ)
    (h : Role) : Antitone ((columnLists d n U s).entry h) := by
  intro p q hpq
  cases h
  · exact Int.ofNat_le.mpr (U.left.colLen_anti p q hpq)
  · exact Int.ofNat_le.mpr (U.right.colLen_anti p q hpq)
  · have : U.output.colLen p.rev ≤ U.output.colLen q.rev :=
      U.output.colLen_anti _ _ (Fin.rev_le_rev.mpr hpq)
    simp only [columnLists]
    omega

/-- The reflection turns the operator `D'` of the complement of a separated triple into the adjoint
of the operator `D` of the triple for the form `E` on framed vectors. The hypotheses `hRect` and
`hPower` are statements about the coefficients of a splitting of the variables. By the last
hypothesis, there are triples with the changed lists that have the coefficient one. -/
theorem IsSeparatedTriple.eventually_adjoint (hU : IsSeparatedTriple d n l U s) (hN : 2 * n ≤ N)
    (hRect : ∀ {n : ℤ}, 2 * d ≤ n → ∀ {x : Role → Fin d → ℤ},
      (∀ p, 0 ≤ x .output p ∧ x .output p ≤ n - 1 - d) →
        splitValue (joinedExponents n x) = rectangleCoefficient n x)
    (hPower : ∀ {τ : SplitIndex d → ℤ}, (∀ p, 0 ≤ τ ⟨.output, p⟩) → ∀ L : ℕ,
      ∑ q, roleSign q.1 * splitValue (moveExponent τ q (-L)) = 0)
    (hStretch : ∀ᶠ M : ℕ in atTop, Even M → ∃ S : DiagramTriple,
      (columnLists d n U s).IsChangedTriple M S ∧ LR.coefficient S.left S.right S.output = 1) :
    ∀ᶠ M : ℕ in atTop, Even M → ∀ S S' : DiagramTriple,
      (columnLists d n U s).IsChangedTriple M S → (columnLists d n U s).dual.IsChangedTriple M S' →
      let τ := tripleExponents d n U s M
      let τ' := joinedExponents ((columnLists d n U s).dual.bigN M)
        ((columnLists d n U s).dual.element M)
      let D := fun w : Role × Fin N → ℂ ↦
        sampleRows M N (rawOperator S (stretchedLeg l M) τ (stretchRows M N w))
      let D' := fun w : Role × Fin N → ℂ ↦
        sampleRows M N (rawOperator S' (stretchedLeg l M) τ' (stretchRows M N w))
      ∀ v ∈ framedVectors n l N, ∀ w ∈ framedVectors n l N, D w ∈ framedVectors n l N →
        D' (reflectRows n l N v) ∈ framedVectors n l N →
        rowForm rowPosition ℂ (reflectRows n l N w) (D' (reflectRows n l N v)) =
          rowForm rowPosition ℂ v (D w) := by
  have hn : (columnLists d n U s).n = n := rfl
  have hanti := antitone_columnLists d n U s
  have hmult := hU.sum_mult
  have hsep := hU.generic
  have hbound := hU.bound
  unfold tripleExponents
  set E := columnLists d n U s
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp [EntryLists.groups] at hmult
    · exact h
  have hl : l + 1 < n := by have := hbound .left ⟨0, hd⟩; omega
  have hLarge := E.eventually_isLarge (l := l) (N := N) hd (fun h p ↦ by
    have := hbound h p; omega) (by omega)
  filter_upwards [hLarge, E.eventually_coefficients_eq l hanti (fun h p ↦ by
      have := hbound h p; omega) hmult hsep hStretch,
    E.dual.eventually_coefficients_eq l (E.antitone_dual hanti) (fun h p ↦ by
      have := hbound h p.rev; simp only [EntryLists.dual]; omega)
      (E.sum_mult_dual.trans hmult) (hsep.mono fun M h hM k hk hk' S hS ↦
        E.sum_changed_dual_ne S hS (h hM k hk hk' _ fun h ↦ (card_map _).trans (hS h)))
      ((hLarge.and hStretch).mono fun M h hM ↦
        (h.1 hM).exists_isChangedTriple_dual hd hn (h.2 hM))]
    with M hD hE hE' hM S S' hS hS' τ τ' _ _ v hv w _ hDw hDv
  rw [(hD hM).rowForm_rawOperator hRect hPower (hE hM).1 hS v w fun i r r' ↦ hDw.1 i r r',
    ((hD hM).dual (by omega)).rowForm_rawOperator hRect hPower (hE' hM).1 hS' _ _
      fun i r r' ↦ hDv.1 i r r', (hD hM).pairSum_dual hn hN hl (hE hM).2 hv w,
    (hD hM).sum_elementTerm_dual hn hN v w]

end Main

end QtSelection.ContentRule
