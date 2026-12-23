import QtSelection.ContentRule.ContentPair
import QtSelection.ContentRule.Enlarged
import QtSelection.ContentRule.InputExchangeForm
import QtSelection.ContentRule.RowProjections
import QtSelection.LR.Hive.Fulton.General
import QtSelection.LR.Hive.Semigroup
import QtSelection.TripleStretch

/-!
# Row spaces of triples with stretched column lengths

Let `U` be a triple with Littlewood–Richardson coefficient one and at most `d` columns. For a large
even integer `M`, we replace the column lengths `c` of `U` by `M ^ 2 c + M a`, where the integers
`a` depend only on the diagram and on `c`, and the numbers of cells remain additive. If every small
change of this kind keeps the coefficient of large multiples positive, then the resulting triple `S`
has the coefficient one, and its row spaces at the leg `L = M ^ 2 (l + 1 / 2)` correspond to those
of `U` at the leg `l`.

For the proof, let `T` be the transpose of `U`. For a fixed `k` and large `M`, the transpose of `S`
is the rowwise sum of `(M ^ 2 - k M) T` and a triple with positive coefficient, and
`(M ^ 2 + k M) T` is the sum of the transpose of `S` and such a triple. The row spaces of a sum
contain those of the summands, and those of a multiple of `T` are row spaces of `T`. So the row
space of the transpose of `S` with the index `L + 1` is the one of `T` with the index `l + 1`. By
the relation between the readings of a triple and of its transpose, the spaces of readings of `U`
and `S` at corresponding cells coincide. The row spaces are described by these spaces and by the
rows in which the values can change.
-/

noncomputable section

namespace QtSelection.ContentRule

open Finset Filter Geometry.MonomialTangent Geometry.Replication

section Sums

/-- The Littlewood–Richardson coefficient of a triple. -/
private abbrev lrCoefficient (T : DiagramTriple) : ℕ := LR.coefficient T.left T.right T.output

/-- The triple whose row lengths are the sums of those of `U` and `V`. -/
private def addRows (U V : DiagramTriple) : DiagramTriple :=
  let f (r : Role) := LR.rowSum univ fun b : Bool ↦ (cond b U V).diagram r
  ⟨f .left, f .right, f .output⟩

variable {S T U V : DiagramTriple}

private theorem rowLen_addRows (r : Role) (i : ℕ) : ((addRows U V).diagram r).rowLen i =
    (U.diagram r).rowLen i + (V.diagram r).rowLen i := by
  cases r <;> simp [addRows]

private theorem triple_ext (h : ∀ r i, (S.diagram r).rowLen i = (T.diagram r).rowLen i) : S = T :=
  have h (r) : S.diagram r = T.diagram r := YoungDiagram.rowLen_injective (funext (h r))
  congr (congr (congrArg DiagramTriple.mk (h .left)) (h .right)) (h .output)

private theorem lrCoefficient_addRows_pos (hU : 0 < lrCoefficient U) (hV : 0 < lrCoefficient V) :
    0 < lrCoefficient (addRows U V) := by
  let n := (univ : Finset (Bool × Role)).sup fun p ↦ ((cond p.1 U V).diagram p.2).colLen 0
  have fit (b : Bool) (r : Role) : ((cond b U V).diagram r).colLen 0 ≤ n :=
    le_sup (f := fun p : Bool × Role ↦ ((cond p.1 U V).diagram p.2).colLen 0) (mem_univ (b, r))
  have fit' (r : Role) := LR.colLen_rowSum_le univ (fun b ↦ (cond b U V).diagram r)
    fun b _ ↦ fit b r
  refine (LR.coefficient_pos_iff_nonempty_hive (fit' .left) (fit' .right) (fit' .output)).mpr ?_
  rw [LR.shapeBoundary_rowSum]
  refine LR.Hive.nonempty_fibre_sum _ _ fun b _ ↦
    (LR.coefficient_pos_iff_nonempty_hive (fit b .left) (fit b .right) (fit b .output)).mp ?_
  cases b
  · exact hV
  · exact hU

private theorem lrCoefficient_eq_one_of_addRows (hU : 0 < lrCoefficient U)
    (hV : 0 < lrCoefficient V) (h : lrCoefficient (addRows U V) = 1) : lrCoefficient U = 1 :=
  LR.local_coefficient_eq_one_of_rowSum (ι := Bool) univ (fun b ↦ (cond b U V).left)
    (fun b ↦ (cond b U V).right) (fun b ↦ (cond b U V).output)
    (fun b _ ↦ by cases b <;> assumption) h (mem_univ true)

private theorem rowLen_diagram_stretch (m : ℕ) (r : Role) (i : ℕ) :
    ((T.stretch m).diagram r).rowLen i = m * (T.diagram r).rowLen i := by
  cases r <;> exact rowLen_stretch ..

private theorem colLen_zero_le {D : YoungDiagram} {N : ℕ} : D.colLen 0 ≤ N ↔ D.rowLen N = 0 := by
  rw [← not_lt, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen,
    Nat.pos_iff_ne_zero, not_not]

/-- The row spaces of a rowwise sum are the sums of the two chains of row spaces. -/
private def RowSpaceSums : Prop := ∀ {S U V : DiagramTriple},
  (∀ r i, (S.diagram r).rowLen i = (U.diagram r).rowLen i + (V.diagram r).rowLen i) →
  0 < LR.coefficient U.left U.right U.output → 0 < LR.coefficient V.left V.right V.output →
  LR.coefficient S.left S.right S.output = 1 → ∀ {N : ℕ},
  (∀ r, (S.diagram r).colLen 0 ≤ N) → ∀ l j,
  rowSpace ℂ S (graphTangentSpace S) N l j =
    chainSum (rowSpace ℂ U (graphTangentSpace U) N l) (rowSpace ℂ V (graphTangentSpace V) N l) j

/-- The row spaces of the tangent space of the union graph. -/
private abbrev graphRowSpace (T : DiagramTriple) (N l j : ℕ) : Submodule ℂ (Role × Fin N → ℂ) :=
  rowSpace ℂ T (graphTangentSpace T) N l j

private theorem antitone_graphRowSpace (hOne : lrCoefficient T = 1) (N l : ℕ) :
    Antitone (graphRowSpace T N l) :=
  antitone_nat_of_succ_le fun _ ↦
    rowSpace_succ_le ℂ _ (fun _ hφ ↦ X_smul_mem_graphTangentSpace hOne hφ) N

variable {N l : ℕ}

/-- The row spaces of a rowwise sum contain those of the first summand. -/
private theorem graphRowSpace_le_addRows (hSum : RowSpaceSums) (hU : 0 < lrCoefficient U)
    (hV : 0 < lrCoefficient V) (hOne : lrCoefficient (addRows U V) = 1)
    (hN : ∀ r, ((addRows U V).diagram r).colLen 0 ≤ N) (j : ℕ) :
    graphRowSpace U N l j ≤ graphRowSpace (addRows U V) N l j := by
  refine le_of_le_of_eq ?_ (hSum rowLen_addRows hU hV hOne hN l j).symm
  refine le_iSup₂_of_le (j, 0) (add_zero j) (le_inf le_rfl ?_)
  exact le_top.trans (rowSpace_zero ℂ _ N l).ge

private theorem lrCoefficient_stretch (hOne : lrCoefficient T = 1) {m : ℕ} (hm : 0 < m) :
    lrCoefficient (T.stretch m) = 1 :=
  LR.coefficient_stretch_eq_one hm hOne

/-- The row spaces of the multiple `m T` with the indices `m i` and `m i + 1` are bounded by
those of `T` with the indices `i` and `i + 1`. -/
private theorem graphRowSpace_stretch (hSum : RowSpaceSums) (hOne : lrCoefficient T = 1)
    (hN : ∀ r, (T.diagram r).colLen 0 ≤ N) (i m : ℕ) :
    graphRowSpace T N l i ≤ graphRowSpace (T.stretch (m + 1)) N l ((m + 1) * i) ∧
      graphRowSpace (T.stretch (m + 1)) N l ((m + 1) * i + 1) ≤ graphRowSpace T N l (i + 1) := by
  induction m with
  | zero =>
    have h : T.stretch (0 + 1) = T := triple_ext fun r i ↦ by simp [rowLen_diagram_stretch]
    simp [h]
  | succ m ih =>
    have h := hSum (N := N) (S := T.stretch (m + 1 + 1)) (U := T.stretch (m + 1)) (V := T)
      (fun r i ↦ by simp only [rowLen_diagram_stretch]; ring)
      (Nat.lt_of_lt_of_eq Nat.one_pos (lrCoefficient_stretch hOne m.succ_pos).symm)
      (Nat.lt_of_lt_of_eq Nat.one_pos hOne.symm)
      (lrCoefficient_stretch hOne (m + 1).succ_pos)
      (fun r ↦ by
        rw [colLen_zero_le, rowLen_diagram_stretch, colLen_zero_le.mp (hN r), mul_zero]) l
    have ha := antitone_graphRowSpace hOne N l
    have ha' := antitone_graphRowSpace (lrCoefficient_stretch hOne m.succ_pos) N l
    simp only [graphRowSpace] at ih ha ha' ⊢
    rw [h, h]
    constructor
    · exact le_iSup₂_of_le ((m + 1) * i, i) (by ring) (le_inf ih.1 le_rfl)
    · refine iSup₂_le fun p hp ↦ ?_
      rcases le_or_gt p.1 ((m + 1) * i) with h' | h'
      · refine inf_le_right.trans (ha ?_)
        have : (m + 1 + 1) * i = (m + 1) * i + i := by ring
        omega
      · exact inf_le_left.trans ((ha' h').trans ih.2)

/-- If a triple `S` is the rowwise sum of `m T` and a positive triple, and `m' T` is the sum of `S`
and a positive triple, then `S` has the coefficient one, and its row space with the index `j`
is the one of `T` with the index `i + 1` whenever `m' i < j ≤ m (i + 1)`. -/
private theorem graphRowSpace_eq_of_between (hSum : RowSpaceSums) (hOne : lrCoefficient T = 1)
    (hN : ∀ r, (T.diagram r).colLen 0 ≤ N) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (hU : 0 < lrCoefficient U) (hV : 0 < lrCoefficient V)
    (hS : S = addRows (T.stretch m) U) (hT : T.stretch m' = addRows S V) :
    lrCoefficient S = 1 ∧ ∀ l i j, m' * i < j → j ≤ m * (i + 1) →
      graphRowSpace S N l j = graphRowSpace T N l (i + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm'.ne'
  have h₁ := lrCoefficient_stretch hOne hm
  have h₂ := lrCoefficient_stretch hOne hm'
  have hS0 : 0 < lrCoefficient S := hS ▸ lrCoefficient_addRows_pos (h₁ ▸ Nat.one_pos) hU
  have hS1 : lrCoefficient S = 1 := lrCoefficient_eq_one_of_addRows hS0 hV (hT ▸ h₂)
  have hNT (r) : ((T.stretch m'.succ).diagram r).colLen 0 ≤ N := by
    rw [colLen_zero_le, rowLen_diagram_stretch, colLen_zero_le.mp (hN r), mul_zero]
  have hNS (r) : (S.diagram r).colLen 0 ≤ N := by
    have h := colLen_zero_le.mp (hNT r)
    rw [hT, rowLen_addRows] at h
    exact colLen_zero_le.mpr (Nat.add_eq_zero_iff.mp h).1
  refine ⟨hS1, fun l i j hij hji ↦ le_antisymm ?_ ?_⟩
  · have h := graphRowSpace_le_addRows (l := l) hSum hS0 hV (hT ▸ h₂) (hT ▸ hNT) j
    rw [← hT] at h
    exact h.trans ((antitone_graphRowSpace h₂ N l hij).trans
      (graphRowSpace_stretch hSum hOne hN i m').2)
  · refine (graphRowSpace_stretch hSum hOne hN (i + 1) m).1.trans
      (((antitone_graphRowSpace h₁ N l) hji).trans ?_)
    subst hS
    exact graphRowSpace_le_addRows hSum (h₁ ▸ Nat.one_pos) hU hS1 hNS j

end Sums

section Readings

variable {S T U : DiagramTriple} {a a' l l' N : ℕ}

/-- In one diagram, the contents of the cells of a hook increase with the column. -/
private theorem content_lt_content_iff {s t : hookCells T a l} (hr : s.1.1 = t.1.1) :
    content s.1 < content t.1 ↔ s.1.2.2 < t.1.2.2 := by
  obtain ⟨⟨r, i, j⟩, hs⟩ := s
  obtain ⟨⟨r', i', j'⟩, ht⟩ := t
  obtain rfl : r = r' := hr
  have hs := mem_hookCells.mp hs
  have ht := mem_hookCells.mp ht
  simp only [hook, Prod.mk.injEq] at hs ht
  have h₁ := arm_add_column hs.1
  have h₂ := arm_add_column ht.1
  have h₃ := leg_add_row hs.1
  have h₄ := leg_add_row ht.1
  simp only [content]
  constructor <;> intro h
  · by_contra h'
    have := (T.diagram r).colLen_anti _ _ (not_lt.mp h')
    omega
  · have := (T.diagram r).colLen_anti _ _ h.le
    omega

/-- The map `J` depends only on the diagrams and the columns of the cells. -/
private theorem hookShift_submatrix (g : hookCells U a l ≃ hookCells S a' l')
    (hr : ∀ s, (g s).1.1 = s.1.1) (hc : ∀ s, (g s).1.2.2 = s.1.2.2) :
    (hookShift S a' l').submatrix g g = hookShift U a l := by
  have h {s t : hookCells U a l} (hs : s.1.1 = .output) (ht : t.1.1 = .output) :
      content (g s).1 < content (g t).1 ↔ content s.1 < content t.1 := by
    rw [content_lt_content_iff ((hr s).trans (hs.trans (ht.symm.trans (hr t).symm))),
      content_lt_content_iff (hs.trans ht.symm), hc, hc]
  ext s u
  have hn (hs : s.1.1 = .output) : IsNext (fun s : hookCells S a' l' ↦ s.1.1) (fun s ↦ content s.1)
      (g s) (g u) ↔ IsNext (fun s : hookCells U a l ↦ s.1.1) (fun s ↦ content s.1) s u := by
    simp only [IsNext, ← g.forall_congr_right, hr]
    refine and_congr_right fun hu ↦ and_congr (h hu hs) (forall_congr' fun t ↦
      forall_congr' fun ht ↦ ?_)
    rw [h ht hs, ← not_lt, h hu ht, not_lt]
  have hf : IsFirst (fun s : hookCells S a' l' ↦ s.1.1) (fun s ↦ content s.1) (g u) ↔
      IsFirst (fun s : hookCells U a l ↦ s.1.1) (fun s ↦ content s.1) u := by
    simp only [IsFirst, ← g.forall_congr_right, hr]
    refine and_congr_right fun hu ↦ forall_congr' fun t ↦ forall_congr' fun ht ↦ ?_
    rw [← not_lt, h hu ht, not_lt]
  simp only [hookShift, shift, Matrix.submatrix_apply, Matrix.of_apply, hr, hf, g.apply_eq_iff_eq]
  by_cases hs : s.1.1 = .output
  · simp only [ite_eq_left hs, hn hs]
  · simp only [ite_eq_right hs]

/-- The bijection of the cells of the transposed triples. -/
private def transposedEquiv (g : hookCells U a l ≃ hookCells S a' l') :
    hookCells U.transpose l a ≃ hookCells S.transpose l' a' :=
  (transposeEquiv U a l).symm.trans (g.trans (transposeEquiv S a' l'))

/-- The map `J` commutes with the bijections of the cells. -/
private theorem readingShift_comp (g : hookCells U a l ≃ hookCells S a' l')
    (hr : ∀ s, (g s).1.1 = s.1.1) (hc : ∀ s, (g s).1.2.2 = s.1.2.2) (v : hookCells S a' l' → ℂ) :
    readingShift S a' l' ℂ v ∘ transposedEquiv g = readingShift U a l ℂ (v ∘ g) := by
  rw [readingShift_apply, readingShift_apply, ← hookShift_submatrix g hr hc]
  funext s
  exact (g.sum_comp _).symm

/-- If a bijection preserves the diagrams and the columns of the cells of two hooks and identifies
the spaces of readings of the transposed triples, then it identifies the spaces of readings of
the triples. -/
private theorem mem_readingSpace_comp_iff (hU : LR.coefficient U.left U.right U.output = 1)
    (hS : LR.coefficient S.left S.right S.output = 1) (g : hookCells U a l ≃ hookCells S a' l')
    (hr : ∀ s, (g s).1.1 = s.1.1) (hc : ∀ s, (g s).1.2.2 = s.1.2.2)
    (h : ∀ x : hookCells S.transpose l' a' → ℂ,
      x ∈ readingSpace ℂ S.transpose (graphTangentSpace S.transpose) l' a' ↔
        x ∘ transposedEquiv g ∈ readingSpace ℂ U.transpose (graphTangentSpace U.transpose) l a)
    (v : hookCells S a' l' → ℂ) :
    v ∈ readingSpace ℂ S (graphTangentSpace S) a' l' ↔
      v ∘ g ∈ readingSpace ℂ U (graphTangentSpace U) a l := by
  have hS' := readingShift_symm_mem_readingSpace_iff a' l' hS (readingShift S a' l' ℂ v)
  have hU' := readingShift_symm_mem_readingSpace_iff a l hU (readingShift U a l ℂ (v ∘ g))
  rw [LinearEquiv.symm_apply_apply] at hS' hU'
  rw [hS', hU', ← readingShift_comp g hr hc, LinearMap.BilinForm.mem_orthogonal_iff,
    LinearMap.BilinForm.mem_orthogonal_iff]
  have hp (s) : cellPosition S.transpose (transposedEquiv g s) = cellPosition U.transpose s :=
    Prod.ext (hr _) (hc _)
  have hE (x y : hookCells S.transpose l' a' → ℂ) :
      rowForm (cellPosition U.transpose) ℂ (x ∘ transposedEquiv g) (y ∘ transposedEquiv g) =
        rowForm (cellPosition S.transpose) ℂ x y := by
    refine (rowForm_equiv (pos' := cellPosition S.transpose) (transposedEquiv g)
      (fun i j ↦ by rw [hp, hp]) _ _).symm.trans ?_
    refine congrArg₂ (rowForm (cellPosition S.transpose) ℂ · ·) ?_ ?_ <;> funext s <;>
      simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  constructor
  · intro H x hx
    have hx' : (x ∘ (transposedEquiv g).symm) ∘ transposedEquiv g = x := by
      rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    have := H _ ((h (x ∘ (transposedEquiv g).symm)).mpr (hx'.symm ▸ hx))
    change rowForm _ ℂ _ _ = 0 at this ⊢
    rwa [← hE, hx'] at this
  · intro H x hx
    exact (hE _ _).symm.trans (H _ ((h x).mp hx))

/-- If two row spaces of two triples coincide and the ends of the intervals are the same, then the
spaces of readings correspond under a bijection of the cells that preserves the rows. -/
private theorem mem_readingSpace_iff_of_rowSpace_eq (hT : ∀ r, (T.diagram r).colLen 0 ≤ N)
    (hS : ∀ r, (S.diagram r).colLen 0 ≤ N) {V : Submodule ℂ (DiagramTangentFamily ℂ T.diagram)}
    {V' : Submodule ℂ (DiagramTangentFamily ℂ S.diagram)}
    (h : rowSpace ℂ S V' N l (a' + 1) = rowSpace ℂ T V N l (a + 1))
    (hE : ∀ p : Role × Fin N, IsEnd S a' l p ↔ IsEnd T a l p)
    (g : hookCells T a l ≃ hookCells S a' l) (hr : ∀ s, (g s).1.1 = s.1.1)
    (hi : ∀ s, (g s).1.2.1 = s.1.2.1) (x : hookCells S a' l → ℂ) :
    x ∈ readingSpace ℂ S V' a' l ↔ x ∘ g ∈ readingSpace ℂ T V a l := by
  let w := castLin ℂ (rowExtension S N a' l) x
  have hw : w ∈ intervalSpace S N a' l ℂ := rowExtension_mem ℂ x
  have hw' : w ∈ intervalSpace T N a l ℂ := by
    simpa only [intervalSpace, IsEndOf, InTail, hE] using hw
  have hx : w ∘ cellRow hS = x := funext fun s ↦ rowExtension_apply_cell ℂ hS
    (((exists_cellRow_iff hS _).mp ⟨s, rfl⟩).1.isEndOf_self) x
  have hg (s) : cellRow hS (g s) = cellRow hT s := Prod.ext (hr s) (Fin.ext (hi s))
  have hx' : w ∘ cellRow hT = x ∘ g := by
    rw [← hx]
    exact funext fun s ↦ congrArg w (hg s).symm
  have h₁ := mem_rowSpace_iff ℂ V' hS (w := w) (a := a') (l := l)
  have h₂ := mem_rowSpace_iff ℂ V hT (w := w) (a := a) (l := l)
  rw [hx, and_iff_right hw] at h₁
  rw [hx', and_iff_right hw'] at h₂
  rw [← h₁, ← h₂, h]

end Readings

section Rows

variable {S T U : DiagramTriple} {M E a l N : ℕ}

/-- The column lengths of `S` differ from `M ^ 2` times those of `U` by at most `E`, which is small
compared with `M ^ 2`. -/
private structure IsStretched (M E : ℕ) (U S : DiagramTriple) : Prop where
  dvd : 4 ∣ M ^ 2
  large : 8 * E + 8 ≤ M ^ 2
  lower : ∀ r p, M ^ 2 * (U.diagram r).colLen p ≤ (S.diagram r).colLen p + E
  upper : ∀ r p, (S.diagram r).colLen p ≤ M ^ 2 * (U.diagram r).colLen p + E

private theorem lt_rowLen_iff_lt_colLen {D : YoungDiagram} {i j : ℕ} :
    j < D.rowLen i ↔ i < D.colLen j := by
  rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]

private theorem mem_hookCells_iff {r : Role} {i j : ℕ} : ((r, i, j) : Cell) ∈ hookCells T a l ↔
    (T.diagram r).colLen j = i + l + 1 ∧ (T.diagram r).rowLen i = a + j + 1 := by
  rw [mem_hookCells, YoungDiagram.mem_iff_lt_rowLen]
  simp only [hook, arm, leg, Prod.mk.injEq]
  have := lt_rowLen_iff_lt_colLen (D := T.diagram r) (i := i) (j := j)
  omega

namespace IsStretched

variable (h : IsStretched M E U S)
include h

/-- The rows between `M ^ 2 i` and `M ^ 2 (i + 1)` have the length of the row `i`, except for those
near the two bounds. -/
private theorem rowLen_eq {r : Role} {i x : ℕ} (h₁ : M ^ 2 * i + E ≤ x)
    (h₂ : x + E < M ^ 2 * i + M ^ 2) : (S.diagram r).rowLen x = (U.diagram r).rowLen i := by
  refine eq_of_forall_lt_iff fun p ↦ ?_
  rw [lt_rowLen_iff_lt_colLen, lt_rowLen_iff_lt_colLen]
  have hl := h.lower r p
  have hu := h.upper r p
  constructor <;> intro hp
  · by_contra h'
    have := Nat.mul_le_mul_left (M ^ 2) (not_lt.mp h')
    omega
  · have := Nat.mul_le_mul_left (M ^ 2) (Nat.succ_le_of_lt hp)
    rw [Nat.mul_succ] at this
    omega

/-- The ends of the intervals for the transposed triples coincide. -/
private theorem isEnd_transpose_iff {d : ℕ} (p : Role × Fin d) :
    IsEnd S.transpose (stretchedLeg l M) a p ↔ IsEnd U.transpose l a p := by
  simp only [IsEnd, diagram_transpose, YoungDiagram.rowLen_transpose, stretchedLeg]
  have h₁ := h.lower p.1 p.2
  have h₂ := h.upper p.1 p.2
  have h₃ := h.lower p.1 (p.2 + a + 1)
  have h₄ := h.upper p.1 (p.2 + a + 1)
  have h₅ := h.large
  obtain ⟨m, hm⟩ := h.dvd
  constructor <;> intro hp
  · by_contra h'
    have := Nat.mul_le_mul_left (M ^ 2) (Nat.sub_le_iff_le_add.mp (not_lt.mp h'))
    rw [Nat.mul_add] at this
    omega
  · have := Nat.mul_le_mul_left (M ^ 2) (Nat.add_le_of_le_sub (by omega) (Nat.succ_le_of_lt hp))
    rw [Nat.mul_add, Nat.mul_succ] at this
    omega

/-- Bounds for the row of the cell with the stretched leg in a column of `S`, where `i` is the row
of the cell with leg `l` in the same column of `U`. -/
private theorem cell_bounds {r : Role} {i x j : ℕ} (hi : (U.diagram r).colLen j = i + l + 1)
    (hx : (S.diagram r).colLen j = x + stretchedLeg l M + 1) :
    M ^ 2 * i + M ^ 2 / 4 ≤ x ∧ x + M ^ 2 / 4 < M ^ 2 * i + M ^ 2 := by
  have h₁ := h.lower r j
  have h₂ := h.upper r j
  have h₃ := h.large
  obtain ⟨m, hm⟩ := h.dvd
  rw [hi, hx, Nat.mul_succ, Nat.mul_add, stretchedLeg] at h₁
  rw [hi, hx, Nat.mul_succ, Nat.mul_add, stretchedLeg] at h₂
  omega

private theorem error_le : E + 1 ≤ M ^ 2 / 4 := by
  have := h.large
  omega

/-- The rows of these two cells have the same length. -/
private theorem rowLen_eq_of_cell {r : Role} {i x j : ℕ} (hi : (U.diagram r).colLen j = i + l + 1)
    (hx : (S.diagram r).colLen j = x + stretchedLeg l M + 1) :
    (S.diagram r).rowLen x = (U.diagram r).rowLen i := by
  have h₁ := h.cell_bounds hi hx
  have h₂ := h.error_le
  exact h.rowLen_eq (by omega) (by omega)

private theorem leg_lt_iff {r : Role} {j : ℕ} :
    stretchedLeg l M < (S.diagram r).colLen j ↔ l < (U.diagram r).colLen j := by
  have h₁ := h.lower r j
  have h₂ := h.upper r j
  have h₃ := h.large
  obtain ⟨m, hm⟩ := h.dvd
  rw [stretchedLeg]
  constructor <;> intro hp
  · by_contra h'
    have := Nat.mul_le_mul_left (M ^ 2) (not_lt.mp h')
    omega
  · have := Nat.mul_le_mul_left (M ^ 2) (Nat.succ_le_of_lt hp)
    rw [Nat.mul_succ] at this
    omega

variable (a l) in
/-- The cells of hook `(a,l)` of `U` and those of hook `(a,L)` of `S` lie in the same columns,
where `L` is the stretched leg. -/
private def cellEquiv : hookCells U a l ≃ hookCells S a (stretchedLeg l M) where
  toFun s := ⟨(s.1.1, (S.diagram s.1.1).colLen s.1.2.2 - stretchedLeg l M - 1, s.1.2.2), by
    obtain ⟨⟨r, i, j⟩, hs⟩ := s
    obtain ⟨hi, ha⟩ := mem_hookCells_iff.mp hs
    have hx : (S.diagram r).colLen j =
        (S.diagram r).colLen j - stretchedLeg l M - 1 + stretchedLeg l M + 1 := by
      have := h.leg_lt_iff.mpr (hi.symm ▸ (by omega) : l < (U.diagram r).colLen j)
      omega
    exact mem_hookCells_iff.mpr ⟨hx, (h.rowLen_eq_of_cell hi hx).trans ha⟩⟩
  invFun s := ⟨(s.1.1, (U.diagram s.1.1).colLen s.1.2.2 - l - 1, s.1.2.2), by
    obtain ⟨⟨r, x, j⟩, hs⟩ := s
    obtain ⟨hx, ha⟩ := mem_hookCells_iff.mp hs
    have hi : (U.diagram r).colLen j = (U.diagram r).colLen j - l - 1 + l + 1 := by
      have := h.leg_lt_iff.mp
        (hx.symm ▸ (by omega) : stretchedLeg l M < (S.diagram r).colLen j)
      omega
    exact mem_hookCells_iff.mpr ⟨hi, (h.rowLen_eq_of_cell hi hx).symm.trans ha⟩⟩
  left_inv s := by
    obtain ⟨⟨r, i, j⟩, hs⟩ := s
    have := (mem_hookCells_iff.mp hs).1
    exact Subtype.ext (Prod.ext rfl (Prod.ext (by simp only; omega) rfl))
  right_inv s := by
    obtain ⟨⟨r, i, j⟩, hs⟩ := s
    have := (mem_hookCells_iff.mp hs).1
    exact Subtype.ext (Prod.ext rfl (Prod.ext (by simp only; omega) rfl))

end IsStretched

/-- The value of a vector at a row of a diagram, or zero after the last row. -/
private def rowValue (w : Role × Fin N → ℂ) (r : Role) (x : ℕ) : ℂ :=
  if h : x < N then w (r, ⟨x, h⟩) else 0

private theorem rowValue_eq_zero {w : Role × Fin N → ℂ} {r : Role} {x : ℕ} (h : N ≤ x) :
    rowValue w r x = 0 := dite_eq_right (not_lt.mpr h)

private theorem stretchRows_apply (w : Role × Fin N → ℂ) (p : Role × Fin (M ^ 2 * N)) :
    stretchRows M N w p = rowValue w p.1 ((p.2 + M ^ 2 / 4) / M ^ 2) := rfl

private theorem sampleRows_apply (z : Role × Fin (M ^ 2 * N) → ℂ) (p : Role × Fin N) :
    sampleRows M N z p = rowValue z p.1 (M ^ 2 * p.2 + M ^ 2 / 4) := rfl

/-- A vector that is constant on the intervals and vanishes on the tails has equal values at a row
that is not an end and at the next row. -/
private theorem rowValue_succ {w : Role × Fin N → ℂ} (hw : w ∈ intervalSpace T N a l ℂ)
    {r : Role} {x : ℕ} (hx : (T.diagram r).rowLen x - (T.diagram r).rowLen (x + l + 1) ≤ a) :
    rowValue w r x = rowValue w r (x + 1) := by
  by_cases h : x < N
  swap
  · rw [rowValue_eq_zero (not_lt.mp h), rowValue_eq_zero (by omega)]
  have hE : ¬ IsEnd T a l (r, (⟨x, h⟩ : Fin N)) := not_lt.mpr hx
  rw [rowValue, dite_eq_left h]
  by_cases h' : x + 1 < N
  · rw [rowValue, dite_eq_left h']
    rcases inTail_or_isEndOf (T := T) (a := a) (l := l) (r, (⟨x, h⟩ : Fin N)) with ht | ⟨e, he⟩
    · rw [hw.2 _ ht, hw.2]
      exact fun i hi ↦ ht i (Fin.le_def.mpr ((Nat.le_succ _).trans (Fin.le_def.mp hi)))
    · refine (hw.1 e _ he).trans (hw.1 e (r, ⟨x + 1, h'⟩) ⟨he.1, he.2.1, ?_, fun i hi ↦
        he.2.2.2 i ?_⟩).symm
      · refine Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp (lt_of_le_of_ne he.2.2.1 ?_)))
        exact fun hpe ↦ hE ((Prod.ext he.2.1.symm hpe : _ = e) ▸ he.1)
      · exact Fin.le_def.mpr ((Nat.le_succ _).trans (Fin.le_def.mp hi))
  · rw [rowValue_eq_zero (not_lt.mp h')]
    refine hw.2 _ fun i hi ↦ ?_
    obtain rfl : (⟨x, h⟩ : Fin N) = i :=
      Fin.ext (by have := Fin.le_def.mp hi; simp only at *; omega)
    exact hE

private theorem rowValue_eq_of_le {w : Role × Fin N → ℂ} (hw : w ∈ intervalSpace T N a l ℂ)
    {r : Role} {x y : ℕ} (hxy : x ≤ y) (h : ∀ k, x ≤ k → k < y →
      (T.diagram r).rowLen k - (T.diagram r).rowLen (k + l + 1) ≤ a) :
    rowValue w r x = rowValue w r y := by
  induction y, hxy using Nat.le_induction with
  | base => rfl
  | succ y hxy ih =>
    exact (ih fun k hk hky ↦ h k hk (by omega)).trans (rowValue_succ hw (h y hxy y.lt_succ_self))

/-- If the values at successive rows that are not ends are equal, then the vector is constant on
the intervals and vanishes on the tails. -/
private theorem mem_intervalSpace_of_rowValue {w : Role × Fin N → ℂ} (h : ∀ r x, x < N →
      (T.diagram r).rowLen x - (T.diagram r).rowLen (x + l + 1) ≤ a →
      rowValue w r x = rowValue w r (x + 1)) : w ∈ intervalSpace T N a l ℂ := by
  have key (r : Role) {x y : ℕ} (hxy : x ≤ y) (hy : y ≤ N) (hE : ∀ k, x ≤ k → k < y →
      (T.diagram r).rowLen k - (T.diagram r).rowLen (k + l + 1) ≤ a) :
      rowValue w r x = rowValue w r y := by
    induction y, hxy using Nat.le_induction with
    | base => rfl
    | succ y hxy ih =>
      exact (ih (by omega) fun k hk hky ↦ hE k hk (by omega)).trans
        (h r y (by omega) (hE y hxy y.lt_succ_self))
  have hval (p : Role × Fin N) : rowValue w p.1 p.2 = w p := dite_eq_left p.2.2
  constructor
  · rintro ⟨r, e⟩ ⟨r', p⟩ ⟨-, hr, hle, hn⟩
    obtain rfl : r = r' := hr
    rw [← hval, ← hval]
    exact key r hle e.2.le fun k hk hke ↦ not_lt.mp (hn ⟨k, hke.trans e.2⟩ hk hke)
  · intro p hp
    rw [← hval, key p.1 p.2.2.le le_rfl fun k hk hkN ↦ not_lt.mp (hp ⟨k, hkN⟩ hk),
      rowValue_eq_zero le_rfl]

namespace IsStretched

variable (h : IsStretched M E U S)
include h

/-- Repeating the values preserves the vectors that are constant on the intervals and vanish on the
tails. -/
private theorem mem_stretched {w : Role × Fin N → ℂ} (hw : w ∈ intervalSpace U N a l ℂ) :
    stretchRows M N w ∈ intervalSpace S (M ^ 2 * N) a (stretchedLeg l M) ℂ := by
  have h₁ := h.error_le
  have hM : 0 < M ^ 2 := by omega
  have hval (r x) : rowValue (stretchRows M N w) r x = rowValue w r ((x + M ^ 2 / 4) / M ^ 2) := by
    by_cases hx : x < M ^ 2 * N
    · exact dite_eq_left hx
    · rw [rowValue_eq_zero (not_lt.mp hx), rowValue_eq_zero]
      rw [Nat.le_div_iff_mul_le hM, Nat.mul_comm]
      omega
  refine mem_intervalSpace_of_rowValue fun r x _ hE ↦ ?_
  rw [hval, hval, Nat.add_right_comm, Nat.succ_div]
  split_ifs with hd
  swap
  · rfl
  refine rowValue_succ hw ?_
  obtain ⟨q, hq⟩ := hd
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hq; omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0.ne'
  rw [Nat.mul_succ] at hq
  have hi : (x + M ^ 2 / 4) / M ^ 2 = i :=
    Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [Nat.mul_comm, Nat.mul_succ]; omega)
  obtain ⟨m, hm⟩ := h.dvd
  rw [hi, ← h.rowLen_eq (x := x) (by omega) (by omega),
    ← h.rowLen_eq (x := x + stretchedLeg l M + 1)]
  · exact hE
  all_goals rw [stretchedLeg, Nat.mul_succ, Nat.mul_add]; omega

/-- So does reading off the values at the rows `M ^ 2 (i + 1 / 4)`. -/
private theorem mem_sampled {z : Role × Fin (M ^ 2 * N) → ℂ}
    (hz : z ∈ intervalSpace S (M ^ 2 * N) a (stretchedLeg l M) ℂ) :
    sampleRows M N z ∈ intervalSpace U N a l ℂ := by
  have h₁ := h.error_le
  obtain ⟨m, hm⟩ := h.dvd
  have hval (r x) : rowValue (sampleRows M N z) r x = rowValue z r (M ^ 2 * x + M ^ 2 / 4) := by
    by_cases hx : x < N
    · exact dite_eq_left hx
    · rw [rowValue_eq_zero (not_lt.mp hx), rowValue_eq_zero]
      have := Nat.mul_le_mul_left (M ^ 2) (not_lt.mp hx)
      omega
  refine mem_intervalSpace_of_rowValue fun r i _ hE ↦ ?_
  rw [hval, hval]
  refine rowValue_eq_of_le hz (by rw [Nat.mul_succ]; omega) fun k hk hk' ↦ ?_
  rw [Nat.mul_succ] at hk'
  refine le_trans (tsub_le_tsub ?_ ?_) hE
  · rw [← h.rowLen_eq (x := M ^ 2 * i + M ^ 2 / 4) (by omega) (by omega)]
    exact (S.diagram r).rowLen_anti _ _ hk
  · rw [← h.rowLen_eq (x := M ^ 2 * (i + l + 1) + 3 * (M ^ 2 / 4)) (by omega) (by omega)]
    refine (S.diagram r).rowLen_anti _ _ ?_
    rw [stretchedLeg, Nat.mul_succ, Nat.mul_add]
    omega

/-- The values at the rows of corresponding cells agree. -/
private theorem stretchRows_cellRow (hU : ∀ r, (U.diagram r).colLen 0 ≤ N)
    (hS : ∀ r, (S.diagram r).colLen 0 ≤ M ^ 2 * N) (w : Role × Fin N → ℂ) (s : hookCells U a l) :
    stretchRows M N w (cellRow hS (h.cellEquiv a l s)) = w (cellRow hU s) := by
  obtain ⟨⟨r, i, j⟩, hs⟩ := s
  have hx : (S.diagram r).colLen j = (S.diagram r).colLen j - stretchedLeg l M - 1 +
      stretchedLeg l M + 1 := (mem_hookCells_iff.mp (h.cellEquiv a l ⟨_, hs⟩).2).1
  have hb := h.cell_bounds (mem_hookCells_iff.mp hs).1 hx
  have hq : ((cellRow hS (h.cellEquiv a l ⟨_, hs⟩)).2 + M ^ 2 / 4) / M ^ 2 = i := by
    change ((S.diagram r).colLen j - stretchedLeg l M - 1 + M ^ 2 / 4) / M ^ 2 = i
    exact Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega)
      (by rw [Nat.mul_comm, Nat.mul_succ]; omega)
  rw [stretchRows_apply, hq]
  exact dite_eq_left (cellRow hU ⟨_, hs⟩).2.2

/-- The value at the row `M ^ 2 (i + 1 / 4)` agrees with the one at the row of the corresponding
cell. -/
private theorem sampleRows_cellRow (hU : ∀ r, (U.diagram r).colLen 0 ≤ N)
    (hS : ∀ r, (S.diagram r).colLen 0 ≤ M ^ 2 * N) {z : Role × Fin (M ^ 2 * N) → ℂ}
    (hz : z ∈ intervalSpace S (M ^ 2 * N) a (stretchedLeg l M) ℂ) (s : hookCells U a l) :
    sampleRows M N z (cellRow hU s) = z (cellRow hS (h.cellEquiv a l s)) := by
  obtain ⟨⟨r, i, j⟩, hs⟩ := s
  obtain ⟨hi, ha⟩ := mem_hookCells_iff.mp hs
  have hx : (S.diagram r).colLen j = (S.diagram r).colLen j - stretchedLeg l M - 1 +
      stretchedLeg l M + 1 := (mem_hookCells_iff.mp (h.cellEquiv a l ⟨_, hs⟩).2).1
  have hb := h.cell_bounds hi hx
  have h₁ := h.error_le
  rw [sampleRows_apply]
  refine (rowValue_eq_of_le hz hb.1 fun k hk hk' ↦ ?_).trans
    (dite_eq_left (cellRow hS (h.cellEquiv a l ⟨_, hs⟩)).2.2)
  have h₂ := h.rowLen_eq (r := r) (i := i) (x := k) (by omega) (by omega)
  have h₃ : j < (S.diagram r).rowLen (k + stretchedLeg l M + 1) :=
    lt_rowLen_iff_lt_colLen.mpr (by omega)
  change (S.diagram r).rowLen k - (S.diagram r).rowLen _ ≤ a
  omega

/-- If the spaces of readings correspond, then the vectors with repeated values and the vectors
sampled at the rows `M ^ 2 (i + 1 / 4)` give the correspondence of the row spaces. -/
private theorem rowSpace_correspondence (hU : ∀ r, (U.diagram r).colLen 0 ≤ N)
    (hS : ∀ r, (S.diagram r).colLen 0 ≤ M ^ 2 * N)
    {V : Submodule ℂ (DiagramTangentFamily ℂ U.diagram)}
    {V' : Submodule ℂ (DiagramTangentFamily ℂ S.diagram)}
    (hR : ∀ v, v ∈ readingSpace ℂ S V' a (stretchedLeg l M) ↔
      v ∘ h.cellEquiv a l ∈ readingSpace ℂ U V a l) :
    (∀ w ∈ rowSpace ℂ U V N l (a + 1),
      stretchRows M N w ∈ rowSpace ℂ S V' (M ^ 2 * N) (stretchedLeg l M) (a + 1)) ∧
    ∀ z ∈ rowSpace ℂ S V' (M ^ 2 * N) (stretchedLeg l M) (a + 1),
      sampleRows M N z ∈ rowSpace ℂ U V N l (a + 1) := by
  constructor
  · intro w hw
    obtain ⟨hw, hv⟩ := (mem_rowSpace_iff ℂ V hU).mp hw
    refine (mem_rowSpace_iff ℂ V' hS).mpr ⟨h.mem_stretched hw, (hR _).mpr ?_⟩
    convert hv using 1
    exact funext fun s ↦ h.stretchRows_cellRow hU hS w s
  · intro z hz
    obtain ⟨hz, hv⟩ := (mem_rowSpace_iff ℂ V' hS).mp hz
    refine (mem_rowSpace_iff ℂ V hU).mpr ⟨h.mem_sampled hz, ?_⟩
    convert (hR _).mp hv using 1
    exact funext fun s ↦ h.sampleRows_cellRow hU hS hz s

end IsStretched

end Rows

section Stretch

variable {d k M : ℕ} {U F G : DiagramTriple} {a : Role → Fin d → ℤ}

private theorem colLen_eq_zero {D : YoungDiagram} (hd : D.rowLen 0 ≤ d) {p : ℕ} (hp : d ≤ p) :
    D.colLen p = 0 := by
  by_contra h
  have := lt_rowLen_iff_lt_colLen.mpr (Nat.pos_of_ne_zero h)
  omega

/-- Suppose that the column lengths `k c + a` and `k c - a` give triples with positive coefficients,
where `c` runs over the column lengths of `U`. Then the column lengths `M ^ 2 c + M a` give a triple
with coefficient one, and the row spaces of its transpose are row spaces of the transpose of `U`. -/
private theorem exists_triple_of_columns (hSum : RowSpaceSums) (hOne : lrCoefficient U = 1)
    (hd : ∀ r, (U.diagram r).rowLen 0 ≤ d) (hFd : ∀ r, (F.diagram r).rowLen 0 ≤ d)
    (hF : ∀ r (p : Fin d), ((F.diagram r).colLen p : ℤ) = k * (U.diagram r).colLen p + a r p)
    (hF0 : 0 < lrCoefficient F) (hGd : ∀ r, (G.diagram r).rowLen 0 ≤ d)
    (hG : ∀ r (p : Fin d), ((G.diagram r).colLen p : ℤ) = k * (U.diagram r).colLen p - a r p)
    (hG0 : 0 < lrCoefficient G) (hM : k < M) :
    ∃ S : DiagramTriple, (∀ r, (S.diagram r).rowLen 0 ≤ d) ∧
      (∀ r (p : Fin d), ((S.diagram r).colLen p : ℤ) =
        M ^ 2 * (U.diagram r).colLen p + M * a r p) ∧
      lrCoefficient S = 1 ∧ ∀ l i j, (M ^ 2 + k * M) * i < j → j ≤ (M ^ 2 - k * M) * (i + 1) →
        graphRowSpace S.transpose d l j = graphRowSpace U.transpose d l (i + 1) := by
  have hM0 : 0 < M := by omega
  have hkM : k * M < M ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hM hM0
  have hpos {T : DiagramTriple} (hT : 0 < lrCoefficient T) :
      0 < lrCoefficient (T.transpose.stretch M) :=
    (LR.coefficient_stretch_pos_iff hM0 _ _ _).mpr
      (hT.trans_eq (LR.coefficient_transpose _ _ _).symm)
  let S := addRows (U.transpose.stretch (M ^ 2 - k * M)) (F.transpose.stretch M)
  have hlen (r : Role) (p : ℕ) : (S.diagram r).rowLen p =
      (M ^ 2 - k * M) * (U.diagram r).colLen p + M * (F.diagram r).colLen p := by
    rw [rowLen_addRows, rowLen_diagram_stretch, rowLen_diagram_stretch, diagram_transpose,
      diagram_transpose, YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose]
  have hT : U.transpose.stretch (M ^ 2 + k * M) = addRows S (G.transpose.stretch M) := by
    refine triple_ext fun r p ↦ ?_
    rw [rowLen_addRows, hlen, rowLen_diagram_stretch, rowLen_diagram_stretch, diagram_transpose,
      diagram_transpose, YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose]
    by_cases hp : p < d
    · have h : (F.diagram r).colLen p + (G.diagram r).colLen p =
          2 * k * (U.diagram r).colLen p := by
        zify
        rw [hF r ⟨p, hp⟩, hG r ⟨p, hp⟩]
        ring
      rw [add_assoc, ← mul_add, h]
      zify [hkM.le]
      ring
    · simp [colLen_eq_zero (hd r) (not_lt.mp hp), colLen_eq_zero (hFd r) (not_lt.mp hp),
        colLen_eq_zero (hGd r) (not_lt.mp hp)]
  have hN (r : Role) : (U.transpose.diagram r).colLen 0 ≤ d := by
    rw [diagram_transpose, YoungDiagram.colLen_transpose]
    exact hd r
  obtain ⟨hS, hrow⟩ := graphRowSpace_eq_of_between hSum
    ((LR.coefficient_transpose _ _ _).trans hOne) hN (Nat.sub_pos_of_lt hkM)
    (Nat.add_pos_left (Nat.pow_pos hM0) _) (hpos hF0) (hpos hG0) rfl hT
  refine ⟨S.transpose, fun r ↦ ?_, fun r p ↦ ?_, (LR.coefficient_transpose _ _ _).trans hS, ?_⟩
  · rw [diagram_transpose, YoungDiagram.rowLen_transpose, colLen_zero_le, hlen,
      colLen_eq_zero (hd r) le_rfl, colLen_eq_zero (hFd r) le_rfl]
    simp
  · rw [diagram_transpose, YoungDiagram.colLen_transpose, hlen]
    push_cast [hkM.le]
    rw [hF]
    ring
  · rw [transpose_transpose]
    exact hrow

variable {S : DiagramTriple} {A : ℕ}

private theorem isStretched_of_columns (hd : ∀ r, (U.diagram r).rowLen 0 ≤ d)
    (hSd : ∀ r, (S.diagram r).rowLen 0 ≤ d)
    (hS : ∀ r (p : Fin d), ((S.diagram r).colLen p : ℤ) =
      M ^ 2 * (U.diagram r).colLen p + M * a r p)
    (hA : ∀ r p, |a r p| ≤ A) (hM : Even M) (hAM : 8 * A + 8 ≤ M) :
    IsStretched M (M * A) U S := by
  have h (r : Role) (p : Fin d) : |(M : ℤ) * a r p| ≤ M * A := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hA r p) (Int.natCast_nonneg M)
  refine ⟨?_, ?_, fun r p ↦ ?_, fun r p ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := hM
    exact ⟨m ^ 2, by ring⟩
  · nlinarith
  · by_cases hp : p < d
    · have h₁ := hS r ⟨p, hp⟩
      have h₂ := (abs_le.mp (h r ⟨p, hp⟩)).1
      zify
      simp only at h₁
      linarith
    · simp [colLen_eq_zero (hd r) (not_lt.mp hp)]
  · by_cases hp : p < d
    · have h₁ := hS r ⟨p, hp⟩
      have h₂ := (abs_le.mp (h r ⟨p, hp⟩)).2
      zify
      simp only at h₁
      linarith
    · simp [colLen_eq_zero (hSd r) (not_lt.mp hp)]

/-- The changes of the column lengths of `U`, divided by `M`. -/
private def columnShift (d : ℕ) (n : ℤ) (U : DiagramTriple) (s : Role → ℤ → ℤ) : Role → Fin d → ℤ
  | .left, p => s .left (U.left.colLen p)
  | .right, p => s .right (U.right.colLen p)
  | .output, p => -s .output (n - U.output.colLen p)

private theorem sum_columnShift {n : ℤ} {s : Role → ℤ → ℤ}
    (hs : ∑ h, ∑ p, s h ((columnLists d n U s).entry h p) = 0) :
    ∑ p, columnShift d n U s .output p =
      ∑ p, columnShift d n U s .left p + ∑ p, columnShift d n U s .right p := by
  have h₁ : ∑ p : Fin d, s .output (n - U.output.colLen p.rev) =
      ∑ p : Fin d, s .output (n - U.output.colLen p) :=
    Equiv.sum_comp Fin.revPerm fun p : Fin d ↦ s .output (n - U.output.colLen p)
  have h₂ (f : Role → ℤ) : ∑ h, f h = f .left + (f .right + f .output) := by
    simp [univ, Fintype.elems, Role.all]
  rw [h₂] at hs
  simp only [columnLists, h₁] at hs
  simp only [columnShift, sum_neg_distrib]
  linarith

/-- For large even `M`, the triple with the changed column lists has the coefficient one, and its
row spaces at the stretched leg correspond to those of `U` at the leg `l`. -/
theorem eventually_exists_stretchedTriple
    (hSum : ∀ {S U V : DiagramTriple},
      (∀ r i, (S.diagram r).rowLen i = (U.diagram r).rowLen i + (V.diagram r).rowLen i) →
      0 < LR.coefficient U.left U.right U.output → 0 < LR.coefficient V.left V.right V.output →
      LR.coefficient S.left S.right S.output = 1 → ∀ {N : ℕ},
      (∀ r, (S.diagram r).colLen 0 ≤ N) → ∀ l j,
      rowSpace ℂ S (graphTangentSpace S) N l j =
        chainSum (rowSpace ℂ U (graphTangentSpace U) N l)
          (rowSpace ℂ V (graphTangentSpace V) N l) j)
    {d n l N : ℕ} {U : DiagramTriple} (s : Role → ℤ → ℤ)
    (hOne : LR.coefficient U.left U.right U.output = 1) (hU : IsFlexible d U)
    (hd : ∀ r, (U.diagram r).rowLen 0 ≤ d) (hN : ∀ r, (U.diagram r).colLen 0 + l + 1 < N)
    (hs : ∑ h, ∑ p, s h ((columnLists d n U s).entry h p) = 0)
    (_hbound : ∀ h p, 2 * l + 3 < (columnLists d n U s).entry h p ∧
      (columnLists d n U s).entry h p < n - 2 * l - 3) :
    ∀ᶠ M : ℕ in atTop, Even M → ∃ S : DiagramTriple, (columnLists d n U s).IsChangedTriple M S ∧
      LR.coefficient S.left S.right S.output = 1 ∧
      (∀ r, (S.diagram r).colLen 0 + stretchedLeg l M + 1 < M ^ 2 * N) ∧
      ∀ j, 1 ≤ j → j ≤ d →
        (∀ w ∈ rowSpace ℂ U (graphTangentSpace U) N l j, stretchRows M N w ∈
          rowSpace ℂ S (graphTangentSpace S) (M ^ 2 * N) (stretchedLeg l M) j) ∧
        ∀ z ∈ rowSpace ℂ S (graphTangentSpace S) (M ^ 2 * N) (stretchedLeg l M) j,
          sampleRows M N z ∈ rowSpace ℂ U (graphTangentSpace U) N l j := by
  let a := columnShift d n U s
  have ha (r) (p q : Fin d) (h : (U.diagram r).colLen p = (U.diagram r).colLen q) :
      a r p = a r q := by
    cases r
    · exact congrArg (fun c : ℕ ↦ s .left c) h
    · exact congrArg (fun c : ℕ ↦ s .right c) h
    · exact congrArg (fun c : ℕ ↦ -s .output (n - c)) h
  have ha0 := sum_columnShift hs
  obtain ⟨k, ⟨F, hFd, hF, hF0⟩, G, hGd, hG, hG0⟩ := ((hU a ha ha0).and
    (hU (-a) (fun r p q h ↦ congrArg Neg.neg (ha r p q h)) (by
      simp only [Pi.neg_apply, sum_neg_distrib, a, ha0]
      ring))).exists
  let A : ℕ := ∑ r, ∑ p, (a r p).natAbs
  have hA (r p) : |a r p| ≤ A := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (single_le_sum (f := fun p ↦ (a r p).natAbs) (fun _ _ ↦ Nat.zero_le _)
      (mem_univ p)).trans (single_le_sum (f := fun r ↦ ∑ p, (a r p).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ r))
  filter_upwards [eventually_ge_atTop (8 * A + 8 + 4 * (k * (l + 1)))] with M hM hEven
  have hkl : k ≤ k * (l + 1) := Nat.le_mul_of_pos_right k l.succ_pos
  obtain ⟨S, hSd, hS, hS1, hrow⟩ := exists_triple_of_columns hSum hOne hd hFd hF hF0 hGd
    (fun r p ↦ (hG r p).trans (sub_eq_add_neg _ _).symm) hG0 (M := M) (by omega)
  have h := isStretched_of_columns hd hSd hS hA hEven (by omega)
  have hleg : stretchedLeg l M + 1 ≤ (M ^ 2 - k * M) * (l + 1) ∧
      (M ^ 2 + k * M) * l < stretchedLeg l M + 1 := by
    have h₁ : 4 * (k * (l + 1)) * M + 8 * M ≤ M ^ 2 := by
      rw [sq, ← add_mul]
      exact Nat.mul_le_mul_right M (by omega)
    have h₂ : 4 * (k * (l + 1)) * M = 4 * (k * M * l) + 4 * (k * M) := by ring
    rw [stretchedLeg, Nat.sub_mul, add_mul, mul_add, mul_add, mul_one, mul_one]
    omega
  have hSN (r) : (S.diagram r).colLen 0 + stretchedLeg l M + 1 < M ^ 2 * N := by
    have h₁ := h.upper r 0
    have h₂ := h.error_le
    have h₃ := Nat.mul_le_mul_left (M ^ 2) (Nat.succ_le_of_lt (hN r))
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add] at h₃
    rw [stretchedLeg]
    omega
  have hcol {T : DiagramTriple} (hT : ∀ r, (T.diagram r).rowLen 0 ≤ d) (r) :
      (T.transpose.diagram r).colLen 0 ≤ d := by
    rw [diagram_transpose, YoungDiagram.colLen_transpose]
    exact hT r
  refine ⟨S, ⟨hSd .left, hSd .right, hSd .output, fun p ↦ hS .left p, fun p ↦ hS .right p,
    fun p ↦ (hS .output p).trans ?_⟩, hS1, hSN, fun j hj _ ↦ ?_⟩
  · simp only [EntryLists.changed, EntryLists.bigN, columnLists, a, columnShift, Fin.rev_rev,
      DiagramTriple.diagram_output]
    ring
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    refine h.rowSpace_correspondence (fun r ↦ by have := hN r; omega)
      (fun r ↦ by have := hSN r; omega) fun v ↦ ?_
    exact mem_readingSpace_comp_iff hOne hS1 (h.cellEquiv j l) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (mem_readingSpace_iff_of_rowSpace_eq (hcol hd) (hcol hSd) (hrow j l _ hleg.2 hleg.1)
        h.isEnd_transpose_iff _ (fun _ ↦ rfl) fun _ ↦ rfl) v

end Stretch

end QtSelection.ContentRule
