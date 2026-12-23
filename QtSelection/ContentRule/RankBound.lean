import QtSelection.ContentRule.AddedRows
import QtSelection.ContentRule.AdjointOperators
import QtSelection.ContentRule.ComplementRows
import QtSelection.ContentRule.ContentProjection
import QtSelection.ContentRule.DescentStep
import QtSelection.ContentRule.FlexibleTriples
import QtSelection.ContentRule.MixedValues
import QtSelection.ContentRule.RawOperator
import QtSelection.ContentRule.RowSums
import QtSelection.ContentRule.SeparatedExponents
import QtSelection.ContentRule.SeparatedLists
import QtSelection.ContentRule.SplitFormulas
import QtSelection.ContentRule.StretchedTriples

/-!
# The rank of the form `E` on the row spaces of two pieces

Let `U` and `V` be distinct pieces of the tableau of a triple with coefficient one such that the
form `E` of their row lengths vanishes. We prove that the rank of `E` on a row space of `U` and a
row space of `V` is at most the dimension of the intersection of the two spaces.

Full rows are added to both triples, and the groups of equal entries in their lists of column
lengths are separated by integers. For a large even integer `M`, the column lengths are stretched by
`M ^ 2` and changed by `M` times these integers. The stretched triple of `U` defines an operator on
the vectors on the rows. It preserves the row spaces of `U` and of `V`, and on the quotient of the
row space of `U` of degree `i` by the next one it is the multiplication by `i`. The reflection of
the rows turns the adjoint operator for `E` into the operator of the complement of `U`, which has
the same properties. So a polynomial in the operator of `U` maps the row space of `V` into the
intersection and does not change the values of `E`.
-/

noncomputable section

namespace QtSelection.ContentRule

open Finset Module Filter Geometry Geometry.MonomialTangent Geometry.Replication

/-! ### The lists of a triple with added rows -/

section Lists

variable {U V : DiagramTriple} {d e n h l N : ℕ}

/-- A sum over the three diagrams. -/
private theorem sum_role {A : Type*} [AddCommMonoid A] (f : Role → A) :
    ∑ r, f r = f .left + f .right + f .output := by
  have h : (univ : Finset Role) = {.left, .right, .output} := rfl
  rw [h, sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]

/-- The length of a row is the number of columns that meet it. -/
private theorem rowLen_eq_card {Y : YoungDiagram} (hd : Y.rowLen 0 ≤ d) (i : ℕ) :
    Y.rowLen i = #{p : Fin d | i < Y.colLen p} := by
  have h := (Y.rowLen_anti 0 i (Nat.zero_le _)).trans hd
  simp only [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
  rw [Fin.card_filter_val_lt, min_eq_right h]

/-- The number of cells is the sum of the lengths of the columns. -/
private theorem card_eq_sum_colLen {Y : YoungDiagram} (hd : Y.rowLen 0 ≤ d) :
    Y.card = ∑ p : Fin d, Y.colLen p := by
  rw [Fin.sum_univ_eq_sum_range fun p ↦ Y.colLen p]
  simpa only [YoungDiagram.card_transpose, YoungDiagram.rowLen_transpose] using
    YoungDiagram.card_eq_sum_range_rowLen Y.transpose (by simpa using hd)

/-- The inputs of a triple with coefficient one are contained in the output. -/
private theorem diagram_le_output (hOne : LR.coefficient U.left U.right U.output = 1) (r : Role) :
    U.diagram r ≤ U.output := by
  have h (D E : YoungDiagram) (h : LR.coefficient D E U.output = 1) : D ≤ U.output :=
    not_not.mp fun hD ↦ by simp [LR.coefficient_eq_zero_of_not_le hD] at h
  cases r
  · exact h _ _ hOne
  · exact h _ _ ((LR.coefficient_comm _ _ _).trans hOne)
  · exact le_rfl

/-- The sum of all entries of the three lists. -/
private theorem sum_entry (hOne : LR.coefficient U.left U.right U.output = 1)
    (hd : ∀ r, (U.diagram r).rowLen 0 ≤ d) (n : ℤ) (s : Role → ℤ → ℤ) :
    ∑ r, ∑ p, (columnLists d n U s).entry r p = n * d := by
  have hcard : U.output.card = U.left.card + U.right.card := by
    by_contra h
    simp [LR.coefficient_eq_zero_of_card_ne h] at hOne
  have h₁ := card_eq_sum_colLen (hd .left)
  have h₂ := card_eq_sum_colLen (hd .right)
  have h₃ := card_eq_sum_colLen (hd .output)
  rw [← Equiv.sum_comp Fin.revPerm] at h₃
  simp only [DiagramTriple.diagram, Fin.revPerm_apply] at h₁ h₂ h₃
  rw [sum_role]
  simp only [columnLists, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Nat.cast_sum]
  rw [← h₁, ← h₂, ← h₃, hcard]
  push_cast
  ring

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

/-- The number of pairs of equal entries of a triple for which the form `E` has the value one. -/
private theorem sum_card_pairs (hd : U.output.rowLen 0 = d) (hdU : ∀ r, (U.diagram r).rowLen 0 ≤ d)
    (hN : ∀ r, (U.diagram r).colLen 0 ≤ N)
    (hSelf : rowForm (rowPosition (N := N)) ℤ (fun p ↦ (U.diagram p.1).rowLen p.2)
      (fun p ↦ (U.diagram p.1).rowLen p.2) = 1) (n : ℤ) (s : Role → ℤ → ℤ) :
    ∑ r, #{p : Fin d × Fin d | (columnLists d n U s).entry r p.1 =
      (columnLists d n U s).entry r p.2} = d ^ 2 + 2 := by
  have h₁ := rowForm_rowLen_eq hd hd hdU hdU hN hN n s s
  have h₂ := sum_congr (rfl : (univ : Finset Role) = univ) fun r _ ↦
    two_mul_card_lt ((columnLists d n U s).entry r)
  have h₃ : #{x : Role × Fin d × Fin d | (columnLists d n U s).entry x.1 x.2.2 <
      (columnLists d n U s).entry x.1 x.2.1} = ∑ r, #{p : Fin d × Fin d |
        (columnLists d n U s).entry r p.2 < (columnLists d n U s).entry r p.1} := by
    simp only [card_filter, Fintype.sum_prod_type]
  rw [sum_add_distrib, ← mul_sum, ← h₃, sum_const, card_univ,
    show Fintype.card Role = 3 from rfl, smul_eq_mul] at h₂
  rw [hSelf] at h₁
  zify at h₂ ⊢
  linarith

/-- If all values have the same multiplicities in two lists, then so do all sets of values. -/
private theorem card_filter_congr {x : Fin d → ℤ} {y : Fin e → ℤ}
    (h : ∀ i, #{p | x p = i} = #{p | y p = i}) (P : ℤ → Prop) [DecidablePred P] :
    #{p | P (x p)} = #{p | P (y p)} := by
  have h' : univ.val.map x = univ.val.map y := Multiset.ext.mpr fun i ↦ by
    rw [Multiset.count_map, Multiset.count_map]
    simp only [eq_comm (a := i)]
    exact h i
  have := congrArg (Multiset.countP P) h'
  rwa [Multiset.countP_map, Multiset.countP_map] at this

/-- The multiplicities in the lists determine the triple. -/
private theorem eq_of_card_eq (hd : ∀ r, (U.diagram r).rowLen 0 ≤ d)
    (he : ∀ r, (V.diagram r).rowLen 0 ≤ e) (n : ℤ) (s s' : Role → ℤ → ℤ)
    (h : ∀ r i, #{p | (columnLists d n U s).entry r p = i} =
      #{p | (columnLists e n V s').entry r p = i}) : U = V := by
  have hrev {d : ℕ} (Y : YoungDiagram) (i : ℕ) : #{p : Fin d | i < Y.colLen p} =
      #{p : Fin d | i < Y.colLen p.rev} := card_equiv Fin.revPerm fun p ↦ by
      simp only [mem_filter, mem_univ, true_and, Fin.revPerm_apply, Fin.rev_rev]
  have key (r) : U.diagram r = V.diagram r := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rw [rowLen_eq_card (hd r), rowLen_eq_card (he r)]
    cases r
    · convert card_filter_congr (h .left) (Int.ofNat i < ·) using 3 <;> exact Int.ofNat_lt.symm
    · convert card_filter_congr (h .right) (Int.ofNat i < ·) using 3 <;> exact Int.ofNat_lt.symm
    · rw [hrev, hrev]
      convert card_filter_congr (h .output) (Int.ofNat i < n - ·) using 3 <;>
        simp only [columnLists, sub_sub_cancel] <;> exact Int.ofNat_lt.symm
  obtain ⟨lam, mu, nu⟩ := U
  obtain ⟨lam', mu', nu'⟩ := V
  exact (DiagramTriple.mk.injEq ..).mpr ⟨key .left, key .right, key .output⟩

/-- The heights of the diagrams of a triple whose entries are far from `0` and `n`. -/
private theorem colLen_bounds {s : Role → ℤ → ℤ}
    (hbound : ∀ r p, 2 * l + 3 < (columnLists d n U s).entry r p ∧
      (columnLists d n U s).entry r p < n - 2 * l - 3) (r : Role) (p : Fin d) :
    2 * l + 3 < (U.diagram r).colLen p ∧ (U.diagram r).colLen p + 2 * l + 3 < n := by
  cases r
  · have := hbound .left p
    simp only [columnLists, DiagramTriple.diagram] at this ⊢
    omega
  · have := hbound .right p
    simp only [columnLists, DiagramTriple.diagram] at this ⊢
    omega
  · have := hbound .output p.rev
    simp only [columnLists, DiagramTriple.diagram, Fin.rev_rev] at this ⊢
    omega

/-- Adding rows preserves the coefficient one. -/
private theorem coefficient_enlargedTriple (hOne : LR.coefficient U.left U.right U.output = 1)
    (hd : ∀ r, (U.diagram r).rowLen 0 ≤ d) (hn : ∀ r, (U.diagram r).colLen 0 ≤ n) :
    LR.coefficient (enlargedTriple d n h U).left (enlargedTriple d n h U).right
      (enlargedTriple d n h U).output = 1 := by
  rw [enlargedTriple, coefficient_complementTriple, coefficient_complementTriple _ hd, hOne]
  · intro r
    have := hn r
    cases r <;> simp only [rectangleHeight] <;> omega
  · intro r
    refine (colLen_complementTriple_le U r 0).trans ?_
    cases r <;> simp only [rectangleHeight] <;> omega
  · exact fun r ↦ rowLen_complementTriple_le U r 0

/-- The first row of the output with added rows has length `d`. -/
private theorem rowLen_output_enlargedTriple (hh : 0 < h) :
    (enlargedTriple d n h U).output.rowLen 0 = d := by
  have h₁ := rowLen_complementTriple (d := d) (a := n + h) (b := n + h) (complementTriple d n n U)
    .output (i := 0) (by simp only [rectangleHeight]; omega)
  have h₂ := rowLen_complementTriple_eq_zero (d := d) (a := n) (b := n) U .output
    (i := rectangleHeight (n + h) (n + h) .output - 1 - 0) (by simp only [rectangleHeight]; omega)
  rwa [h₂, Nat.sub_zero] at h₁

/-- The entries of the lists of a triple with added rows are far from `0` and `n + 3 h`. -/
private theorem bound_enlargedTriple (hOne : LR.coefficient U.left U.right U.output = 1)
    (hd : ∀ r, (U.diagram r).rowLen 0 ≤ d) (hn : U.output.colLen 0 < n) (hh : 2 * l + 4 < h)
    (s : Role → ℤ → ℤ) (r : Role) (p : Fin d) :
    2 * l + 3 < (columnLists d ((n + 3 * h : ℕ) : ℤ) (enlargedTriple d n h U) s).entry r p ∧
      (columnLists d ((n + 3 * h : ℕ) : ℤ) (enlargedTriple d n h U) s).entry r p <
        ((n + 3 * h : ℕ) : ℤ) - 2 * l - 3 := by
  have hle (r) := YoungDiagram.colLen_le_of_le (diagram_le_output hOne r) 0
  have h₁ (r) (p : Fin d) := ((U.diagram r).colLen_anti 0 p (Nat.zero_le _)).trans (hle r)
  push_cast
  rw [columnLists_enlargedTriple s hd hn.le hle]
  cases r
  · have := h₁ .left p
    simp only [columnLists, DiagramTriple.diagram] at this ⊢
    omega
  · have := h₁ .right p
    simp only [columnLists, DiagramTriple.diagram] at this ⊢
    omega
  · have := h₁ .output p.rev
    simp only [columnLists, DiagramTriple.diagram] at this ⊢
    omega

/-- Adding rows to two triples does not change the form `E` of the row lengths. -/
private theorem rowForm_enlargedTriple (hU : LR.coefficient U.left U.right U.output = 1)
    (hV : LR.coefficient V.left V.right V.output = 1) (hd : U.output.rowLen 0 = d)
    (he : V.output.rowLen 0 = e) (hdU : ∀ r, (U.diagram r).rowLen 0 ≤ d)
    (heV : ∀ r, (V.diagram r).rowLen 0 ≤ e) (hnU : U.output.colLen 0 ≤ n)
    (hnV : V.output.colLen 0 ≤ n) (hh : 0 < h) (hNU : U.output.colLen 0 ≤ N)
    (hNV : V.output.colLen 0 ≤ N) {N' : ℕ}
    (hNU' : ∀ r, ((enlargedTriple d n h U).diagram r).colLen 0 ≤ N')
    (hNV' : ∀ r, ((enlargedTriple e n h V).diagram r).colLen 0 ≤ N') :
    rowForm (rowPosition (N := N')) ℤ (fun p ↦ ((enlargedTriple d n h U).diagram p.1).rowLen p.2)
        (fun p ↦ ((enlargedTriple e n h V).diagram p.1).rowLen p.2) =
      rowForm (rowPosition (N := N)) ℤ (fun p ↦ (U.diagram p.1).rowLen p.2)
        (fun p ↦ (V.diagram p.1).rowLen p.2) := by
  have hle (r) := YoungDiagram.colLen_le_of_le (diagram_le_output hU r) 0
  have hle' (r) := YoungDiagram.colLen_le_of_le (diagram_le_output hV r) 0
  rw [rowForm_rowLen_eq hd he hdU heV (fun r ↦ (hle r).trans hNU) (fun r ↦ (hle' r).trans hNV)
      n 0 0, rowForm_rowLen_eq (rowLen_output_enlargedTriple hh) (rowLen_output_enlargedTriple hh)
      (fun r ↦ rowLen_complementTriple_le _ r 0) (fun r ↦ rowLen_complementTriple_le _ r 0)
      hNU' hNV' (n + 3 * h) 0 0]
  simp only [columnLists_enlargedTriple 0 hdU hnU hle, columnLists_enlargedTriple 0 heV hnV hle',
    add_lt_add_iff_right]

end Lists

/-! ### The operators -/

section Operators

variable {U V : DiagramTriple} {d e n l M N : ℕ} {s s' : Role → ℤ → ℤ}

private theorem rowLen_eq_zero {Y : YoungDiagram} {i : ℕ} (h : Y.colLen 0 ≤ i) :
    Y.rowLen i = 0 := by
  by_contra h'
  have := YoungDiagram.mem_iff_lt_colLen.mp
    (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h'))
  omega

/-- The row spaces vanish if the degree exceeds the lengths of the rows. -/
private theorem rowSpace_eq_bot (hd : ∀ r, (U.diagram r).rowLen 0 ≤ d) {j : ℕ} (hj : d < j) :
    rowSpace ℂ U (graphTangentSpace U) N l j = ⊥ := by
  refine eq_bot_iff.mpr fun w ⟨φ, _, hφ⟩ ↦ funext fun p ↦ ?_
  have h := (((U.diagram p.1).rowLen_anti 0 p.2 (Nat.zero_le _)).trans (hd p.1)).trans_lt hj
  rw [hφ p ((Nat.sub_le _ _).trans_lt h)]
  exact rowReading_of_not_eligible _ _ _ _ _ fun he ↦ absurd he.1 (not_le_of_gt h)

/-- The row spaces of a triple with coefficient one decrease with the degree. -/
private theorem antitone_rowSpace (hOne : LR.coefficient U.left U.right U.output = 1) (N l : ℕ) :
    Antitone (rowSpace ℂ U (graphTangentSpace U) N l) :=
  antitone_nat_of_succ_le fun _ ↦
    rowSpace_succ_le ℂ _ (fun _ hφ ↦ X_smul_mem_graphTangentSpace hOne hφ) N

/-- The stretched vector has the original values at the rows `M ^ 2 (i + 1 / 4)`. -/
private theorem sampleRows_stretchRows (hM : 0 < M) (w : Role × Fin N → ℂ) :
    sampleRows M N (stretchRows M N w) = w := by
  funext ⟨r, i⟩
  have hM : 0 < M ^ 2 := by positivity
  have h₁ : M ^ 2 * i + M ^ 2 / 4 < M ^ 2 * N := by
    have := Nat.mul_le_mul_left (M ^ 2) (Nat.succ_le_of_lt i.2)
    rw [Nat.mul_succ] at this
    omega
  have h₂ : (M ^ 2 * i + M ^ 2 / 4 + M ^ 2 / 4) / M ^ 2 = i := by
    rw [add_assoc, Nat.mul_add_div hM, Nat.div_eq_of_lt (by omega), add_zero]
  change (if h : M ^ 2 * i + M ^ 2 / 4 < M ^ 2 * N then stretchRows M N w (r, ⟨_, h⟩) else 0) = _
  rw [dite_eq_left h₁]
  change (if h : (M ^ 2 * i + M ^ 2 / 4 + M ^ 2 / 4) / M ^ 2 < N then w (r, ⟨_, h⟩) else 0) = _
  simp only [h₂, i.2, dite_true]

/-- The operator of a stretched triple on the vectors of the original triple. -/
private def rowOperator (S : DiagramTriple) (l M N : ℕ) (τ : SplitIndex d → ℤ) :
    Module.End ℂ (Role × Fin N → ℂ) :=
  sampleRows M N ∘ₗ
    { toFun := rawOperator S (stretchedLeg l M) τ
      map_add' := rawOperator_add
      map_smul' := rawOperator_smul } ∘ₗ stretchRows M N

/-- For large even `M`, the triple with the changed lists exists and has the coefficient one. -/
private theorem eventually_exists_changedTriple (hU : IsSeparatedTriple d n l U s) :
    ∀ᶠ M : ℕ in atTop, Even M → ∃ S : DiagramTriple,
      (columnLists d n U s).IsChangedTriple M S ∧ LR.coefficient S.left S.right S.output = 1 :=
  (eventually_exists_stretchedTriple (l := l) (N := ∑ r, (U.diagram r).colLen 0 + l + 2)
    @rowSpace_rowSum s hU.one hU.flexible hU.width (fun r ↦ by
      have := single_le_sum (f := fun r ↦ (U.diagram r).colLen 0) (fun _ _ ↦ Nat.zero_le _)
        (mem_univ r)
      omega) hU.sum_shift hU.bound).mono fun _ h hM ↦ (h hM).imp fun _ h ↦ ⟨h.1, h.2.1⟩

/-- For large even `M`, the operator of a separated triple acts on the quotient of the row space of
degree `i` by the next one as the number `i`. -/
private theorem eventually_rowOperator_sub_mem (hU : IsSeparatedTriple d n l U s)
    (hN : ∀ r, (U.diagram r).colLen 0 + l + 1 < N) :
    ∀ᶠ M : ℕ in atTop, Even M → ∃ S : DiagramTriple, (columnLists d n U s).IsChangedTriple M S ∧
      ∀ i ≤ d, ∀ v ∈ rowSpace ℂ U (graphTangentSpace U) N l i,
        rowOperator S l M N (tripleExponents d n U s M) v - (i : ℂ) • v ∈
          rowSpace ℂ U (graphTangentSpace U) N l (i + 1) := by
  filter_upwards [hU.eventually_isNearSplit, hU.eventually_splitWeight,
    hU.eventually_sum_splitValue splitValue_joinedExponents (eventually_exists_changedTriple hU),
    eventually_exists_stretchedTriple @rowSpace_rowSum s hU.one hU.flexible hU.width hN
      hU.sum_shift hU.bound, eventually_gt_atTop 0] with M h₁ h₂ h₃ h₄ hM₀ hM
  obtain ⟨S, hS, hOne, hSN, hSpace⟩ := h₄ hM
  refine ⟨S, hS, fun i hi v hv ↦ ?_⟩
  have hz : stretchRows M N v ∈
      rowSpace ℂ S (graphTangentSpace S) (M ^ 2 * N) (stretchedLeg l M) i := by
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    · exact (rowSpace_zero ℂ _ _ _).symm ▸ Submodule.mem_top
    · exact (hSpace i hi' hi).1 v hv
  have h := rawOperator_sub_mem i fun w hw ↦ mixedValue_of_splitWeight_one hOne
    (fun r ↦ by have := hSN r; omega) (h₁ hM) (h₂ hM S hS) (h₃ hM S hS) hz hw
  have h' : rowOperator S l M N (tripleExponents d n U s M) v - (i : ℂ) • v = sampleRows M N
      (rawOperator S (stretchedLeg l M) (tripleExponents d n U s M) (stretchRows M N v) -
        (i : ℂ) • stretchRows M N v) := by
    rw [map_sub, map_smul, sampleRows_stretchRows hM₀]
    rfl
  rw [h']
  rcases hi.lt_or_eq with hi | rfl
  · exact (hSpace (i + 1) (by omega) hi).2 _ h
  · have hd (r) : (S.diagram r).rowLen 0 ≤ i := by
      cases r
      exacts [hS.left_width, hS.right_width, hS.output_width]
    rw [rowSpace_eq_bot hd (Nat.lt_succ_self _), Submodule.mem_bot] at h
    rw [h, map_zero]
    exact zero_mem _

/-- For large even `M`, the operator of a separated triple preserves the row spaces of a second
triple if the form `E` of the row lengths vanishes. -/
private theorem eventually_rowOperator_mem (hU : IsSeparatedTriple d n l U s)
    (hOne : LR.coefficient V.left V.right V.output = 1) (he : ∀ r, (V.diagram r).rowLen 0 ≤ e)
    (hV : IsFlexible e V) (hbound : ∀ h p, 2 * l + 3 < (columnLists e n V s').entry h p ∧
      (columnLists e n V s').entry h p < n - 2 * l - 3)
    (hsV : ∑ h, ∑ p, s' h ((columnLists e n V s').entry h p) = 0)
    (hs : ∀ h p q, (columnLists d n U s).entry h p = (columnLists e n V s').entry h q →
      s h ((columnLists d n U s).entry h p) < s' h ((columnLists e n V s').entry h q))
    (hNU : ∀ r, (U.diagram r).colLen 0 ≤ N) (hNV : ∀ r, (V.diagram r).colLen 0 + l + 1 < N)
    (hUV : rowForm (rowPosition (N := N)) ℤ (fun p ↦ (U.diagram p.1).rowLen p.2)
      (fun p ↦ (V.diagram p.1).rowLen p.2) = 0) :
    ∀ᶠ M : ℕ in atTop, Even M → ∀ S, (columnLists d n U s).IsChangedTriple M S →
      ∀ k, 1 ≤ k → k ≤ e → ∀ w ∈ rowSpace ℂ V (graphTangentSpace V) N l k,
        rowOperator S l M N (tripleExponents d n U s M) w ∈
          rowSpace ℂ V (graphTangentSpace V) N l k := by
  have hNV' (r) : (V.diagram r).colLen 0 ≤ N := by have := hNV r; omega
  have hWeight : ∀ᶠ M : ℕ in atTop, Even M → ∀ S, (columnLists e n V s').IsChangedTriple M S →
      splitWeight S (tripleExponents d n U s M) = 0 := by
    apply hU.eventually_splitWeight_other (N := N) <;> assumption
  filter_upwards [hU.eventually_isNearSplit, hWeight,
    hU.eventually_sum_splitValue splitValue_joinedExponents (eventually_exists_changedTriple hU),
    eventually_exists_stretchedTriple @rowSpace_rowSum s' hOne hV he hNV hsV hbound]
    with M h₁ h₂ h₃ h₄ hM S hS k hk hke w hw
  obtain ⟨S', hS', hOne', hSN, hSpace⟩ := h₄ hM
  exact (hSpace k hk hke).2 _ (rawOperator_mem (fun z hz ↦ mixedValue_of_splitWeight_zero hOne'
    (fun r ↦ by have := hSN r; omega) (h₁ hM) (h₂ hM S' hS') hk ((hSpace k hk hke).1 w hw) hz)
    (h₃ hM S hS))

/-- The bound of the rank of `E` for two triples whose lists are separated. -/
private theorem finrank_rowForm_le (hU : IsSeparatedTriple d n l U s)
    (hOne : LR.coefficient V.left V.right V.output = 1) (he : ∀ r, (V.diagram r).rowLen 0 ≤ e)
    (hV : IsFlexible e V) (hbound : ∀ h p, 2 * l + 3 < (columnLists e n V s').entry h p ∧
      (columnLists e n V s').entry h p < n - 2 * l - 3)
    (hsV : ∑ h, ∑ p, s' h ((columnLists e n V s').entry h p) = 0)
    (hs : ∀ h p q, (columnLists d n U s).entry h p = (columnLists e n V s').entry h q →
      s h ((columnLists d n U s).entry h p) < s' h ((columnLists e n V s').entry h q))
    (hUV : rowForm (rowPosition (N := 2 * n)) ℤ (fun p ↦ (U.diagram p.1).rowLen p.2)
      (fun p ↦ (V.diagram p.1).rowLen p.2) = 0) {j k : ℕ} (hj : 1 ≤ j) (hjd : j ≤ d) (hk : 1 ≤ k)
    (hke : k ≤ e) :
    let X := rowSpace ℂ U (graphTangentSpace U) (2 * n) l j
    let Y := rowSpace ℂ V (graphTangentSpace V) (2 * n) l k
    finrank ℂ (LinearMap.range ((rowForm (rowPosition (N := 2 * n)) ℂ).domRestrict₁₂ X Y)) ≤
      finrank ℂ (X ⊓ Y : Submodule ℂ (Role × Fin (2 * n) → ℂ)) := by
  intro X Y
  let U' := complementTriple d n n U
  let D := columnLists d n U s
  have hcU := colLen_bounds hU.bound
  have hcV := colLen_bounds hbound
  have hU₀ (r) : (U.diagram r).colLen 0 + 2 * l + 3 < n := (hcU r ⟨0, by omega⟩).2
  have hV₀ (r) : (V.diagram r).colLen 0 + 2 * l + 3 < n := (hcV r ⟨0, by omega⟩).2
  have hl : l + 1 < n := by have := hU₀ .left; omega
  have hhigh (r) : n ≤ rectangleHeight n n r ∧ rectangleHeight n n r ≤ 2 * n := by
    cases r <;> simp only [rectangleHeight] <;> omega
  have hcol (r) (p : Fin d) : (U'.diagram r).colLen p =
      rectangleHeight n n r - (U.diagram r).colLen p.rev := by
    rw [colLen_complementTriple _ r p.2, Fin.val_rev]
    congr 2
    omega
  have hU' : IsSeparatedTriple d (2 * n) l U' D.dual.shift := hU.complementTriple
  have hDual : columnLists d ((2 * n : ℕ) : ℤ) U' D.dual.shift = D.dual := by
    rw [Nat.cast_mul]
    exact (columnLists_dual s hU.width fun r ↦ by have := hU₀ r; have := hhigh r; omega).symm
  have hN (r) : (U.diagram r).colLen 0 + l + 1 < 2 * n := by have := hU₀ r; omega
  have hN' (r) : (U'.diagram r).colLen 0 + l + 1 < 2 * n := by
    have h₁ := hcol r ⟨0, by omega⟩
    have h₂ := hcU r (Fin.rev ⟨0, by omega⟩)
    have h₃ := hhigh r
    dsimp only at h₁
    omega
  have h₁ := eventually_rowOperator_sub_mem hU hN
  have h₂ := eventually_rowOperator_sub_mem hU' hN'
  have h₃ := eventually_rowOperator_mem hU hOne he hV hbound hsV hs
    (fun r ↦ by have := hN r; omega) (fun r ↦ by have := hV₀ r; omega) hUV
  have h₄ := hU.eventually_adjoint (N := 2 * n) le_rfl splitValue_joinedExponents
    sum_splitValue_moveExponent (eventually_exists_changedTriple hU)
  simp only [tripleExponents, hDual] at h₂
  obtain ⟨M, ⟨h₁, h₂, h₃, h₄⟩, hM⟩ :=
    ((h₁.and (h₂.and (h₃.and h₄))).and_frequently Nat.frequently_even).exists
  let τ' : SplitIndex d → ℤ := joinedExponents (D.dual.bigN M) (D.dual.element M)
  obtain ⟨S, hS, h₁⟩ := h₁ hM
  obtain ⟨S', hS', h₂⟩ := h₂ hM
  replace h₃ := h₃ hM S hS k hk hke
  replace h₄ := h₄ hM S S' hS hS'
  have hX : X ≤ framedVectors n l (2 * n) := rowSpace_le_framedVectors hU.one hU.width
    (fun r p ↦ by have := hcU r p; omega)
    (fun r p ↦ by have := hcU r p; have := hhigh r; omega) hj hjd
  let X' := rowSpace ℂ U' (graphTangentSpace U') (2 * n) l j
  have hX' : X' ≤ framedVectors n l (2 * n) :=
    rowSpace_le_framedVectors hU'.one hU'.width
      (fun r p ↦ by have := hcU r p.rev; have := hcol r p; have := hhigh r; omega)
      (fun r p ↦ by have := hcU r p.rev; have := hcol r p; have := hhigh r; omega) hj hjd
  have hY : Y ≤ framedVectors n l (2 * n) := rowSpace_le_framedVectors hOne he
    (fun r p ↦ by have := hcV r p; omega)
    (fun r p ↦ by have := hcV r p; have := hhigh r; omega) hk hke
  have hMap := map_reflectRows_rowSpace hU.one hU.width (n := n) (l := l) (N := 2 * n)
    (fun r p ↦ by have := hcU r p; omega)
    (fun r p ↦ by have := hcU r p; have := hhigh r; omega) le_rfl hj hjd
  have hR : ∀ v ∈ X, reflectRows n l (2 * n) v ∈ X' :=
    fun v hv ↦ hMap.le (Submodule.mem_map_of_mem hv)
  have hRR : ∀ v ∈ X, reflectRows n l (2 * n) (reflectRows n l (2 * n) v) = v :=
    fun v hv ↦ reflectRows_reflectRows le_rfl hl (hX hv)
  have hRR' : ∀ v ∈ X', reflectRows n l (2 * n) (reflectRows n l (2 * n) v) = v :=
    fun v hv ↦ reflectRows_reflectRows le_rfl hl (hX' hv)
  have hR' : ∀ v ∈ X', reflectRows n l (2 * n) v ∈ X := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := hMap.ge hv
    exact (hRR u hu).symm ▸ hu
  have hAdjoint : ∀ v ∈ X, ∀ w ∈ Y, rowForm rowPosition ℂ v
      (rowOperator S l M (2 * n) (tripleExponents d n U s M) w) =
        rowForm rowPosition ℂ (reflectRows n l (2 * n)
          (rowOperator S' l M (2 * n) τ' (reflectRows n l (2 * n) v))) w := by
    intro v hv w hw
    have hv' := hR v hv
    have hDv := hX' <| (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ hv')).mp
      (antitone_rowSpace hU'.one _ _ (Nat.le_succ j) (h₂ j hjd _ hv'))
    refine (h₄ v (hX hv) w (hY hw) (hY (h₃ w hw)) hDv).symm.trans ?_
    rw [← rowForm_reflectRows le_rfl hl (hY hw) (reflectRows_mem le_rfl hl hDv),
      reflectRows_reflectRows le_rfl hl hDv]
    rfl
  have hTop := rowSpace_zero ℂ (graphTangentSpace U) (2 * n) l
  have hAnti := antitone_rowSpace hU'.one (2 * n) l
  have hBot : rowSpace ℂ U' (graphTangentSpace U') (2 * n) l (d + 1) = ⊥ :=
    rowSpace_eq_bot hU'.width (Nat.lt_succ_self d)
  apply finrank_range_le_of_operators (rowForm rowPosition ℂ) (d := d)
    (X := rowSpace ℂ U (graphTangentSpace U) (2 * n) l)
    (X' := rowSpace ℂ U' (graphTangentSpace U') (2 * n) l)
    (D := rowOperator S l M (2 * n) (tripleExponents d n U s M))
    (D' := rowOperator S' l M (2 * n) τ') (R := reflectRows n l (2 * n)) <;> assumption

end Operators

/-! ### The pieces of a tableau -/

section Pieces

private theorem colLen_boundary_le (t : Filling) (r : Role) :
    (t.boundary.diagram r).colLen 0 ≤ t.length := by
  by_contra! h
  have := (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr h)
  cases r <;> simp [DiagramTriple.diagram, Filling.boundary, Filling.shape] at this

private theorem length_le_of_mem_pieces {t U : Filling} (hU : U ∈ t.pieces) :
    U.length ≤ t.length := by
  obtain ⟨C, -, rfl⟩ := List.mem_map.mp hU
  exact (List.length_filter_le _ _).trans (by simp)

/-- If `E(U,V) = 0` for two distinct pieces `U` and `V` of the tableau of a triple with coefficient
one, then the rank of `E` on a row space of `U` and a row space of `V` is at most the dimension of
the intersection of these spaces. -/
theorem contentRank : ContentRank := by
  intro t ht hOne U hU V hV hne N hN hE l j k hj hk X Y
  have hU₁ := ht.coefficient_eq_one_of_mem_pieces hOne hU
  have hV₁ := ht.coefficient_eq_one_of_mem_pieces hOne hV
  have hUt := ht.of_mem_pieces hU
  have hVt := ht.of_mem_pieces hV
  have hUN := ((colLen_boundary_le U .output).trans (length_le_of_mem_pieces hU)).trans hN
  have hVN := ((colLen_boundary_le V .output).trans (length_le_of_mem_pieces hV)).trans hN
  have hUV : U.boundary ≠ V.boundary := fun h ↦ hne <|
    ((Filling.coefficient_eq_one_iff _).mp hU₁).unique ⟨hUt, rfl⟩ ⟨hVt, h.symm⟩
  have hUs := rowForm_piece_self ht hOne hN hU
  have hVs := rowForm_piece_self ht hOne hN hV
  have hUf := finrank_cappedBoundaryDirections_eq_one_of_mem_pieces ht hOne hU
  have hVf := finrank_cappedBoundaryDirections_eq_one_of_mem_pieces ht hOne hV
  obtain ⟨d, hd⟩ : ∃ d, U.boundary.output.rowLen 0 = d := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, V.boundary.output.rowLen 0 = e := ⟨_, rfl⟩
  have hdU (r) := (YoungDiagram.rowLen_le_of_le (diagram_le_output hU₁ r) 0).trans_eq hd
  have heV (r) := (YoungDiagram.rowLen_le_of_le (diagram_le_output hV₁ r) 0).trans_eq he
  have hcU (r) := YoungDiagram.colLen_le_of_le (diagram_le_output hU₁ r) 0
  have hcV (r) := YoungDiagram.colLen_le_of_le (diagram_le_output hV₁ r) 0
  by_cases hjd : j ≤ d
  swap
  · have hX : X = ⊥ := rowSpace_eq_bot hdU (not_le.mp hjd)
    exact (LinearMap.finrank_range_le _).trans
      ((Submodule.finrank_eq_zero.mpr hX).trans_le (Nat.zero_le _))
  by_cases hke : k ≤ e
  swap
  · have hY : Y = ⊥ := rowSpace_eq_bot heV (not_le.mp hke)
    have : Subsingleton Y := Submodule.subsingleton_iff_eq_bot.mpr hY
    exact (Submodule.finrank_le _).trans (finrank_zero_of_subsingleton.trans_le (Nat.zero_le _))
  obtain ⟨n, hn⟩ : ∃ n, U.boundary.output.colLen 0 + V.boundary.output.colLen 0 + 2 * l + 5 = n :=
    ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, 2 * l + 5 = h := ⟨_, rfl⟩
  refine finrank_rowForm_le_of_enlarged (N := 2 * (n + 3 * h)) (n := n) (h := h)
    (fun h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ _ hw ↦
      exists_mem_rowSpace_complementTriple h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ hw) hU₁ hV₁ hd.le he.le
    (by omega) (by omega) (by omega) (by omega) hj hjd hk hke ?_ hUN hVN
  let U' := enlargedTriple d n h U.boundary
  let V' := enlargedTriple e n h V.boundary
  have hU' : LR.coefficient U'.left U'.right U'.output = 1 :=
    coefficient_enlargedTriple hU₁ hdU fun r ↦ (hcU r).trans (by omega)
  have hV' : LR.coefficient V'.left V'.right V'.output = 1 :=
    coefficient_enlargedTriple hV₁ heV fun r ↦ (hcV r).trans (by omega)
  have hdU' (r) : (U'.diagram r).rowLen 0 ≤ d := rowLen_complementTriple_le _ r 0
  have heV' (r) : (V'.diagram r).rowLen 0 ≤ e := rowLen_complementTriple_le _ r 0
  have hbU := bound_enlargedTriple (n := n) (h := h) (l := l) hU₁ hdU (by omega) (by omega)
  have hbV := bound_enlargedTriple (n := n) (h := h) (l := l) hV₁ heV (by omega) (by omega)
  have hNU (r) : (U'.diagram r).colLen 0 ≤ 2 * (n + 3 * h) := by
    have : (U'.diagram r).colLen 0 + 2 * l + 3 < n + 3 * h :=
      (colLen_bounds (hbU 0) r ⟨0, by omega⟩).2
    omega
  have hNV (r) : (V'.diagram r).colLen 0 ≤ 2 * (n + 3 * h) := by
    have : (V'.diagram r).colLen 0 + 2 * l + 3 < n + 3 * h :=
      (colLen_bounds (hbV 0) r ⟨0, by omega⟩).2
    omega
  have hUU' := (rowForm_enlargedTriple hU₁ hU₁ hd hd hdU hdU (n := n) (h := h) (by omega)
    (by omega) (by omega) hUN hUN hNU hNU).trans hUs
  have hVV' := (rowForm_enlargedTriple hV₁ hV₁ he he heV heV (n := n) (h := h) (by omega)
    (by omega) (by omega) hVN hVN hNV hNV).trans hVs
  have hUV' := (rowForm_enlargedTriple hU₁ hV₁ hd he hdU heV (n := n) (h := h) (by omega)
    (by omega) (by omega) hUN hVN hNU hNV).trans hE
  have hdO : U'.output.rowLen 0 = d := rowLen_output_enlargedTriple (by omega)
  have heO : V'.output.rowLen 0 = e := rowLen_output_enlargedTriple (by omega)
  obtain ⟨s, s', hs, hs', hlt, hgen⟩ := exists_shifts (by omega) (by omega)
    ((n + 3 * h : ℕ) : ℤ) (columnLists d ((n + 3 * h : ℕ) : ℤ) U' 0).entry
    (columnLists e ((n + 3 * h : ℕ) : ℤ) V' 0).entry (sum_entry hU' hdU' _ 0)
    (sum_entry hV' heV' _ 0) (sum_card_pairs hdO hdU' hNU hUU' _ 0)
    (sum_card_pairs heO heV' hNV hVV' _ 0) fun h' ↦ hUV <| by
      refine eq_of_card_eq hdU heV n 0 0 fun r i ↦ ?_
      have := h' r (i + h)
      push_cast at this
      simpa only [U', V', columnLists_enlargedTriple 0 hdU (n := n) (by omega) hcU,
        columnLists_enlargedTriple 0 heV (n := n) (by omega) hcV, add_left_inj] using this
  exact finrank_rowForm_le (s := s) (s' := s') (n := n + 3 * h)
    ⟨hU', hdU', hbU s, hs, sum_mult_sq hdO hdU' hNU hUU' _ s,
      isFlexible_enlargedTriple hUf hUt hU₁ hd (by omega) (by omega), hgen⟩ hV' heV'
    (isFlexible_enlargedTriple hVf hVt hV₁ he (by omega) (by omega)) (hbV s') hs' hlt hUV' hj hjd
    hk hke

end Pieces

end QtSelection.ContentRule
