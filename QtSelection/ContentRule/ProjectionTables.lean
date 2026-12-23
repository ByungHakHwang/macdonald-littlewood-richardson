import QtSelection.ContentRule.ContentTheorem
import QtSelection.ContentRule.InputExchangeForm
import QtSelection.ContentRule.ProjectionSort

/-!
# Matrices of the projections as lists

The computation of the right projections onto the spaces of readings uses integer matrices indexed
by the rows of the three diagrams, padded to `N` rows. We store these matrices as lists, so that the
computation can be evaluated. The first part defines the insertion of an operator into a list for
the stored matrices and compares it with the insertion of linear maps.

The maps `ρ`, `ι` and `J` have matrices indexed by the cells of a hook. A cell is determined by its
diagram and its row, so we extend these matrices by zero to matrices indexed by rows. The second
part gives the entries of these extensions in terms of the row lengths, and computes with them the
operator `Π - ι J⁻¹ P J ρ` and the matrix `ρ R ι`. For an LR-one triple, we prove that these are
right projections if `P` and `R` are.
-/

noncomputable section

namespace QtSelection.ContentRule

open Matrix

section Tables

/-- An integer matrix indexed by the rows of the three diagrams, stored as a list of its rows. -/
abbrev Table := List (Position × List (Position × ℤ))

/-- An entry of a stored matrix. -/
def Table.entry (A : Table) (p q : Position) : ℤ := (((A.lookup p).getD []).lookup q).getD 0

/-- The rows of the three diagrams, padded to `N` rows. -/
def rowList (N : ℕ) : List (Role × Fin N) :=
  [Role.left, .right, .output].flatMap fun r ↦ (List.finRange N).map (r, ·)

/-- The integer matrices indexed by the rows of the three diagrams, padded to `N` rows. -/
abbrev RowMatrix (N : ℕ) := Matrix (Role × Fin N) (Role × Fin N) ℤ

/-- The list of the entries of a matrix. -/
def store {N : ℕ} (M : RowMatrix N) : Table :=
  (rowList N).map fun p ↦ (rowPosition p, (rowList N).map fun q ↦ (rowPosition q, M p q))

/-- The matrix with the stored entries. -/
def Table.matrix (N : ℕ) (A : Table) : RowMatrix N :=
  .of fun p q ↦ A.entry (rowPosition p) (rowPosition q)

/-- The product of two stored matrices. -/
def Table.mul (N : ℕ) (A B : Table) : Table := store (A.matrix N * B.matrix N)

/-- The stored matrix of `1 - A`. -/
def Table.compl (N : ℕ) (A : Table) : Table := store (1 - A.matrix N)

/-- The powers of a stored matrix. -/
def Table.pow (N : ℕ) (A : Table) : ℕ → Table
  | 0 => store (1 : RowMatrix N)
  | 1 => A
  | k + 2 => (A.pow N (k + 1)).mul N A

/-- The insertion of a stored matrix into a list by the comparisons in `insertProjection`. -/
def insertTable (N m : ℕ) : Table → List Table → List Table
  | Q, [] => [Q]
  | Q, R :: Rs => (((R.compl N).mul N (Q.compl N)).pow N m).compl N ::
      insertTable N m ((Q.mul N R).pow N m) Rs

/-- The list obtained by inserting operators one after another into the empty list. -/
def insertTables (N m : ℕ) (Qs : List Table) : List Table :=
  Qs.foldl (fun Rs Q ↦ insertTable N m Q Rs) []

variable {N : ℕ}

private theorem lookup_map {α β γ : Type*} [BEq β] [LawfulBEq β] {xs : List α} {f : α → β}
    (hf : f.Injective) (g : α → γ) {x : α} (hx : x ∈ xs) :
    (xs.map fun x ↦ (f x, g x)).lookup (f x) = some (g x) := by
  induction xs with
  | nil => simp at hx
  | cons y xs ih =>
    rw [List.map_cons, List.lookup_cons]
    by_cases h : x = y
    · simp [h]
    · rw [beq_eq_false_iff_ne.mpr fun h' ↦ h (hf h')]
      exact ih ((List.mem_cons.mp hx).resolve_left h)

private theorem mem_rowList (p : Role × Fin N) : p ∈ rowList N := by
  obtain ⟨r, i⟩ := p
  cases r <;> simp [rowList]

private theorem matrix_store (M : RowMatrix N) : (store M).matrix N = M := by
  ext p q
  rw [Table.matrix, of_apply, Table.entry, store,
    lookup_map rowPosition_injective _ (mem_rowList p), Option.getD_some,
    lookup_map rowPosition_injective _ (mem_rowList q), Option.getD_some]

private theorem matrix_mul (A B : Table) :
    (A.mul N B).matrix N = A.matrix N * B.matrix N := matrix_store _

private theorem matrix_compl (A : Table) : (A.compl N).matrix N = 1 - A.matrix N := matrix_store _

private theorem matrix_pow (A : Table) (k : ℕ) : (A.pow N k).matrix N = A.matrix N ^ k := by
  induction k with
  | zero => exact matrix_store _
  | succ k ih =>
    cases k with
    | zero => rw [zero_add, pow_one]; rfl
    | succ k => rw [Table.pow, matrix_mul, ih, ← pow_succ]

/-- The linear map of a stored matrix. -/
def Table.toEnd (N : ℕ) (A : Table) : Module.End ℂ (Role × Fin N → ℂ) := castLin ℂ (A.matrix N)

private theorem castLin_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) (k : ℕ) :
    castLin ℂ (M ^ k) = (castLin ℂ M ^ k : Module.End ℂ (ι → ℂ)) := by
  induction k with
  | zero => exact castLin_one ℂ
  | succ k ih => rw [pow_succ, castLin_mul, ih, pow_succ, Module.End.mul_eq_comp]

private theorem insertTable_map (m : ℕ) (Q : Table) (Rs : List Table) :
    (insertTable N m Q Rs).map (Table.toEnd N) =
      insertProjection m (Q.toEnd N) (Rs.map (Table.toEnd N)) := by
  induction Rs generalizing Q with
  | nil => rfl
  | cons R Rs ih =>
    rw [insertTable, List.map_cons, ih, List.map_cons, insertProjection]
    congr 1
    · simp only [Table.toEnd, matrix_compl, matrix_pow, matrix_mul, castLin_sub, castLin_pow,
        castLin_mul, castLin_one]
      rfl
    · rw [Table.toEnd, matrix_pow, matrix_mul, castLin_pow, castLin_mul]
      rfl

/-- The insertion of stored matrices is the insertion of their linear maps. -/
theorem insertTables_map (m : ℕ) (Qs : List Table) :
    (insertTables N m Qs).map (Table.toEnd N) = insertProjections m (Qs.map (Table.toEnd N)) := by
  induction Qs using List.reverseRecOn with
  | nil => rfl
  | append_singleton Qs Q ih =>
    rw [insertTables, List.foldl_concat, insertTable_map, List.map_append, List.map_cons,
      List.map_nil, insertProjections_concat, ← ih, insertTables]

end Tables

section Rows

variable (T : DiagramTriple) {N : ℕ} (a l : ℕ)

/-- The row contains a cell of hook `(a,l)`. -/
def IsCellRow (p : Role × Fin N) : Prop :=
  IsEnd T a l p ∧ (T.diagram p.1).rowLen p.2 - (T.diagram p.1).rowLen (p.2 + l) ≤ a

instance (p : Role × Fin N) : Decidable (IsCellRow T a l p) := by unfold IsCellRow; infer_instance

/-- The row `q` is the last row of a cell of hook `(a,l)` weakly before the row `e`. -/
def IsLastCellRow (e q : Role × Fin N) : Prop :=
  IsCellRow T a l q ∧
    (rowPosition q = rowPosition e ∨ Precedes (rowPosition q) (rowPosition e)) ∧
      ∀ k : Role × Fin N, IsCellRow T a l k →
        rowPosition k = rowPosition e ∨ Precedes (rowPosition k) (rowPosition e) →
          ¬ Precedes (rowPosition q) (rowPosition k)

instance (e q : Role × Fin N) : Decidable (IsLastCellRow T a l e q) := by
  unfold IsLastCellRow; infer_instance

variable (N)

/-- The matrix of `ρ`, with the cells replaced by their rows. -/
def restrictionRows : RowMatrix N := .of fun p q ↦ if IsCellRow T a l p then
  (if IsValueRow T a l p q then 1 else 0) - (if IsTailStart T a l q then 1 else 0) else 0

/-- The matrix of `ι`, with the cells replaced by their rows. -/
def extensionRows : RowMatrix N := .of fun p q ↦
  if ∃ e, IsEndOf T a l e p ∧ IsLastCellRow T a l e q then 1 else 0

/-- The matrix of `J` or of its inverse, with the cells replaced by their rows. The function `c`
gives the order of the output rows. It decreases for `J` and increases for the inverse. -/
def shiftRows (c : ℕ → ℤ) : RowMatrix N := .of fun p q ↦
  if IsCellRow T a l p ∧ IsCellRow T a l q then
    (if p.1 = .output then (if q.1 = .output ∧ c q.2 < c p.2 ∧ ∀ k : Role × Fin N,
        IsCellRow T a l k → k.1 = .output → c k.2 < c p.2 → c k.2 ≤ c q.2 then 1 else 0)
      else if p = q then 1 else 0) -
    (if q.1 = .output ∧ ∀ k : Role × Fin N,
        IsCellRow T a l k → k.1 = .output → c k.2 ≤ c q.2 then 1 else 0)
  else 0

/-- The position of the cell that corresponds to the cell of hook `(a,l)` in a row under the
transposition of the diagrams and the exchange of the inputs. -/
def dualPosition (p : Role × Fin N) : Position :=
  (swapRole p.1, (T.diagram p.1).rowLen p.2 - (a + 1))

/-- A matrix for the triple that is obtained by transposition and by the exchange of the inputs, as
a matrix for the given triple. -/
def dualRows (P : Table) : RowMatrix N := .of fun p q ↦
  if IsCellRow T a l p ∧ IsCellRow T a l q then
    P.entry (dualPosition T N a p) (dualPosition T N a q) else 0

/-- The stored matrix of the operator `Π - ι J⁻¹ P J ρ`, where `P` is a matrix for the triple that
is obtained by transposition and by the exchange of the inputs. -/
def stageTable (P : Table) : Table :=
  store (rowProjection T N a l - (((((store (extensionRows T N a l)).mul N
    (store (shiftRows T N a l fun i ↦ i))).mul N (store (dualRows T N a l P))).mul N
      (store (shiftRows T N a l fun i ↦ -i))).mul N (store (restrictionRows T N a l))).matrix N)

/-- The stored matrix of `ρ R ι`, with the cells replaced by their rows. -/
def returnTable (R : Table) : Table :=
  ((store (restrictionRows T N a l)).mul N R).mul N (store (extensionRows T N a l))

end Rows

section Extension

variable {T : DiagramTriple} {N a l : ℕ} (hN : ∀ r, (T.diagram r).colLen 0 ≤ N)

variable (T N a l) in
/-- The matrix that restricts a vector on the rows to the rows of the cells. -/
private abbrev pick : Matrix (hookCells T a l) (Role × Fin N) ℤ :=
  pickMatrix rowPosition (cellPosition T)

private theorem cellRow_injective : (cellRow (a := a) (l := l) hN).Injective := fun _ _ h ↦
  cellPosition_injective (congrArg rowPosition h)

private theorem isCellRow_iff {p : Role × Fin N} :
    IsCellRow T a l p ↔ ∃ s : hookCells T a l, cellRow hN s = p :=
  (exists_cellRow_iff hN p).symm

private theorem pick_apply (s : hookCells T a l) (q : Role × Fin N) :
    pick T N a l s q = if q = cellRow hN s then 1 else 0 :=
  if_congr (rowPosition_injective.eq_iff (b := cellRow hN s)) rfl rfl

/-- In one diagram, the lower one of two cells of a hook has the smaller content. -/
private theorem content_lt_iff {s t : hookCells T a l} (h : s.1.1 = t.1.1) :
    content s.1 < content t.1 ↔ t.1.2.1 < s.1.2.1 := by
  obtain ⟨⟨r, i, j⟩, hs⟩ := s
  obtain ⟨⟨r', i', j'⟩, ht⟩ := t
  obtain rfl : r = r' := h
  obtain ⟨hs, hs'⟩ := mem_hookCells.mp hs
  obtain ⟨ht, ht'⟩ := mem_hookCells.mp ht
  have h₁ : arm (T.diagram r) (i, j) + (j + 1) = (T.diagram r).rowLen i := arm_add_column hs
  have h₂ : arm (T.diagram r) (i', j') + (j' + 1) = (T.diagram r).rowLen i' := arm_add_column ht
  have h₃ : arm (T.diagram r) (i, j) = a := congrArg Prod.fst hs'
  have h₄ : arm (T.diagram r) (i', j') = a := congrArg Prod.fst ht'
  simp only [content]
  rcases le_total i i' with hi | hi
  · have := (T.diagram r).rowLen_anti i i' hi
    obtain rfl | hi := hi.eq_or_lt <;> omega
  · have := (T.diagram r).rowLen_anti i' i hi
    obtain rfl | hi := hi.eq_or_lt <;> omega

private theorem hookShift_transpose_eq :
    (hookShift T.transpose l a).submatrix (transposeEquiv T a l) (transposeEquiv T a l) =
      shift (fun s : hookCells T a l ↦ s.1.1) fun s ↦ -content s.1 := by
  have hc (s : hookCells T a l) : content (transposeEquiv T a l s).1 = -content s.1 := by
    simp [content, transposeEquiv, transposeCell]
  ext s t
  simp only [hookShift, shift, submatrix_apply, of_apply, IsNext, IsFirst,
    ← (transposeEquiv T a l).forall_congr_right, hc, (transposeEquiv T a l).injective.eq_iff]
  rfl

variable (T a l) in
/-- A stored matrix for the triple that is obtained by transposition and by the exchange of the
inputs, as a matrix on the cells of the given triple. -/
def dualMatrix (P : Table) : Matrix (hookCells T a l) (hookCells T a l) ℤ :=
  .of fun s t ↦ P.entry (swapRole s.1.1, s.1.2.2) (swapRole t.1.1, t.1.2.2)

include hN

private theorem pick_mul_transpose : pick T N a l * (pick T N a l)ᵀ = 1 := by
  ext s t
  simp only [mul_apply, transpose_apply, pick_apply hN, one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, (cellRow_injective hN).eq_iff]

private theorem eq_mul_pick {κ : Type*} {X : Matrix κ (hookCells T a l) ℤ}
    {Y : Matrix κ (Role × Fin N) ℤ} (h : ∀ p s, Y p (cellRow hN s) = X p s)
    (h₀ : ∀ p q, ¬ IsCellRow T a l q → Y p q = 0) : Y = X * pick T N a l := by
  ext p q
  rw [mul_apply]
  by_cases hq : IsCellRow T a l q
  · obtain ⟨s, rfl⟩ := (isCellRow_iff hN).mp hq
    simp [h, pick_apply hN, (cellRow_injective hN).eq_iff]
  · rw [h₀ p q hq]
    refine (Finset.sum_eq_zero fun s _ ↦ ?_).symm
    rw [pick_apply hN, ite_eq_right fun h ↦ hq ((isCellRow_iff hN).mpr ⟨s, h.symm⟩), mul_zero]

private theorem eq_transpose_pick_mul {κ : Type*} {X : Matrix (hookCells T a l) κ ℤ}
    {Y : Matrix (Role × Fin N) κ ℤ} (h : ∀ s q, Y (cellRow hN s) q = X s q)
    (h₀ : ∀ p q, ¬ IsCellRow T a l p → Y p q = 0) : Y = (pick T N a l)ᵀ * X := by
  have := eq_mul_pick hN (X := Xᵀ) (Y := Yᵀ) (fun p s ↦ h s p) fun p q ↦ h₀ q p
  rw [← Matrix.transpose_transpose Y, this, transpose_mul, Matrix.transpose_transpose]

private theorem eq_pick_mul_pick {X : Matrix (hookCells T a l) (hookCells T a l) ℤ}
    {Y : RowMatrix N} (h : ∀ s t, Y (cellRow hN s) (cellRow hN t) = X s t)
    (h₀ : ∀ p q, ¬ (IsCellRow T a l p ∧ IsCellRow T a l q) → Y p q = 0) :
    Y = (pick T N a l)ᵀ * X * pick T N a l := by
  rw [Matrix.mul_assoc]
  refine eq_transpose_pick_mul hN (fun s q ↦ ?_) fun p q hp ↦ h₀ p q fun h ↦ hp h.1
  have := eq_mul_pick hN (X := X) (Y := Y.submatrix (cellRow hN) id) h
    fun s q hq ↦ h₀ _ q fun h ↦ hq h.2
  exact congrFun (congrFun this s) q

private theorem restrictionRows_eq :
    restrictionRows T N a l = (pick T N a l)ᵀ * rowRestriction T N a l := by
  refine eq_transpose_pick_mul hN (fun s q ↦ ?_) fun p q hp ↦ ite_eq_right hp
  have hs := (isCellRow_iff hN).mpr ⟨s, rfl⟩
  have he (e : EndRow T N a l) : endPosition T N a l e = cellPosition T s ↔ e = ⟨_, hs.1⟩ :=
    ⟨fun h ↦ Subtype.ext (rowPosition_injective h), fun h ↦ h ▸ rfl⟩
  rw [restrictionRows, of_apply, ite_eq_left hs, rowRestriction, mul_apply]
  simp only [cellRestriction, pickMatrix, of_apply, he, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

private theorem extensionRows_eq :
    extensionRows T N a l = rowExtension T N a l * pick T N a l := by
  refine eq_mul_pick hN (fun p s ↦ ?_) fun p q hq ↦ ite_eq_right fun ⟨e, _, h⟩ ↦ hq h.1
  have hL (e : EndRow T N a l) : cellExtension T N a l e s =
      if IsLastCellRow T a l e.1 (cellRow hN s) then 1 else 0 := by
    refine if_congr ?_ rfl rfl
    refine Iff.trans (and_congr_right fun _ ↦ ?_)
      (and_iff_right ((isCellRow_iff hN).mpr ⟨s, rfl⟩)).symm
    exact ⟨fun h k hk ↦ by obtain ⟨t, rfl⟩ := (isCellRow_iff hN).mp hk; exact h t,
      fun h t ↦ h _ ((isCellRow_iff hN).mpr ⟨t, rfl⟩)⟩
  rw [rowExtension, mul_apply]
  simp only [hL, spread, extensionRows, of_apply]
  by_cases hp : ∃ e, IsEndOf T a l e p
  · obtain ⟨e, he⟩ := hp
    have h₁ (k : EndRow T N a l) : IsEndOf T a l k.1 p ↔ k = ⟨e, he.1⟩ :=
      ⟨fun h ↦ Subtype.ext (h.unique he), fun h ↦ h ▸ he⟩
    have h₂ : (∃ k, IsEndOf T a l k p ∧ IsLastCellRow T a l k (cellRow hN s)) ↔
        IsLastCellRow T a l e (cellRow hN s) :=
      ⟨fun ⟨k, hk, h⟩ ↦ hk.unique he ▸ h, fun h ↦ ⟨e, he, h⟩⟩
    simp only [h₁, h₂, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rw [ite_eq_right fun ⟨k, hk, _⟩ ↦ hp ⟨k, hk⟩]
    exact (Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right fun h ↦ hp ⟨_, h⟩, zero_mul]).symm

private theorem shiftRows_eq {c : ℕ → ℤ} {c' : hookCells T a l → ℤ}
    (hc : ∀ s t : hookCells T a l, s.1.1 = .output → t.1.1 = .output →
      (c s.1.2.1 < c t.1.2.1 ↔ c' s < c' t)) :
    shiftRows T N a l c = (pick T N a l)ᵀ * shift (fun s ↦ s.1.1) c' * pick T N a l := by
  refine eq_pick_mul_pick hN (fun s t ↦ ?_) fun p q h ↦ ite_eq_right h
  have hc' (s t : hookCells T a l) (hs : s.1.1 = .output) (ht : t.1.1 = .output) :
      c s.1.2.1 ≤ c t.1.2.1 ↔ c' s ≤ c' t := by
    rw [← not_lt, ← not_lt, hc t s ht hs]
  have hall (P : Role × Fin N → Prop) :
      (∀ k, IsCellRow T a l k → P k) ↔ ∀ k : hookCells T a l, P (cellRow hN k) :=
    ⟨fun h k ↦ h _ ((isCellRow_iff hN).mpr ⟨k, rfl⟩),
      fun h k hk ↦ by obtain ⟨k, rfl⟩ := (isCellRow_iff hN).mp hk; exact h k⟩
  rw [shiftRows, of_apply, ite_eq_left ⟨(isCellRow_iff hN).mpr ⟨s, rfl⟩, (isCellRow_iff hN).mpr
    ⟨t, rfl⟩⟩, shift, of_apply]
  simp only [hall, (cellRow_injective hN).eq_iff]
  congr 1
  · by_cases hs : s.1.1 = .output
    · refine if_congr .rfl (if_congr (and_congr_right fun ht ↦ and_congr (hc t s ht hs)
        (forall_congr' fun k ↦ forall_congr' fun hk ↦ ?_)) rfl rfl) rfl
      exact imp_congr (hc k s hk hs) (hc' k t hk ht)
    · exact (ite_eq_right hs).trans (ite_eq_right hs).symm
  · exact if_congr (and_congr_right fun ht ↦ forall_congr' fun k ↦ forall_congr' fun hk ↦
      hc' k t hk ht) rfl rfl

private theorem shiftRows_neg : shiftRows T N a l (fun i ↦ -i) =
    (pick T N a l)ᵀ * hookShift T a l * pick T N a l :=
  shiftRows_eq hN fun s t hs ht ↦ by
    rw [content_lt_iff (hs.trans ht.symm)]
    omega

private theorem shiftRows_pos : shiftRows T N a l (fun i ↦ i) = (pick T N a l)ᵀ *
    (hookShift T.transpose l a).submatrix (transposeEquiv T a l) (transposeEquiv T a l) *
      pick T N a l := by
  rw [hookShift_transpose_eq]
  exact shiftRows_eq hN fun s t hs ht ↦ by
    rw [neg_lt_neg_iff, content_lt_iff (ht.trans hs.symm), Nat.cast_lt]

private theorem dualRows_eq (P : Table) :
    dualRows T N a l P = (pick T N a l)ᵀ * dualMatrix T a l P * pick T N a l := by
  refine eq_pick_mul_pick hN (fun s t ↦ ?_) fun p q h ↦ ite_eq_right h
  have h (s : hookCells T a l) : dualPosition T N a (cellRow hN s) =
      (swapRole s.1.1, s.1.2.2) := by
    have hs := mem_hookCells.mp s.2
    have h₁ : arm _ s.1.2 + (s.1.2.2 + 1) = (T.diagram s.1.1).rowLen s.1.2.1 :=
      arm_add_column hs.1
    have h₂ : arm _ s.1.2 = a := congrArg Prod.fst hs.2
    refine Prod.ext rfl ?_
    change (T.diagram s.1.1).rowLen s.1.2.1 - (a + 1) = _
    omega
  rw [dualRows, of_apply, ite_eq_left ⟨(isCellRow_iff hN).mpr ⟨s, rfl⟩, (isCellRow_iff hN).mpr
    ⟨t, rfl⟩⟩, h, h]
  rfl

/-- The stored matrix `stageTable` is that of the operator `Π - ι J⁻¹ P J ρ`. -/
theorem matrix_stageTable (P : Table) : (stageTable T N a l P).matrix N =
    rowProjection T N a l - rowExtension T N a l *
      ((hookShift T.transpose l a).submatrix (transposeEquiv T a l) (transposeEquiv T a l) *
        dualMatrix T a l P * hookShift T a l) * rowRestriction T N a l := by
  have h {κ : Type} (X : Matrix (hookCells T a l) κ ℤ) :
      pick T N a l * ((pick T N a l)ᵀ * X) = X := by
    rw [← Matrix.mul_assoc, pick_mul_transpose hN, Matrix.one_mul]
  simp only [stageTable, matrix_store, matrix_mul, extensionRows_eq hN, restrictionRows_eq hN,
    shiftRows_neg hN, shiftRows_pos hN, dualRows_eq hN, Matrix.mul_assoc, h]

/-- The entries of the stored matrix `returnTable` are those of `ρ R ι`. -/
theorem entry_returnTable (R : Table) (s t : hookCells T a l) :
    (returnTable T N a l R).entry (cellPosition T s) (cellPosition T t) =
      (rowRestriction T N a l * R.matrix N * rowExtension T N a l) s t := by
  have h₁ {κ : Type} (X : Matrix (hookCells T a l) κ ℤ) (q : κ) :
      ((pick T N a l)ᵀ * X) (cellRow hN s) q = X s q := by
    simp [mul_apply, pick_apply hN, (cellRow_injective hN).eq_iff]
  have h₂ {κ : Type} (X : Matrix κ (hookCells T a l) ℤ) (p : κ) :
      (X * pick T N a l) p (cellRow hN t) = X p t := by
    simp [mul_apply, pick_apply hN, (cellRow_injective hN).eq_iff]
  change (returnTable T N a l R).matrix N (cellRow hN s) (cellRow hN t) = _
  simp only [returnTable, matrix_store, matrix_mul, extensionRows_eq hN, restrictionRows_eq hN]
  rw [← Matrix.mul_assoc, h₂, Matrix.mul_assoc, Matrix.mul_assoc, h₁, Matrix.mul_assoc]

end Extension

section Projections

/-- The stored matrix has, at the rows of the cells of hook `(a,l)`, the entries of the right
projection onto the space of readings. -/
def IsReadingTable (T : DiagramTriple) (a l : ℕ) (A : Table) : Prop :=
  IsRightProjection (rowForm (cellPosition T) ℂ) (readingSpace ℂ T (graphTangentSpace T) a l)
    (castLin ℂ (.of fun s t ↦ A.entry (cellPosition T s) (cellPosition T t)))

variable {T : DiagramTriple} {N a l : ℕ}

private theorem exists_isRightProjection_transpose {P : Table}
    (hP : IsReadingTable (swapInputs T.transpose) l a P) :
    ∃ P' : (hookCells T.transpose l a → ℂ) →ₗ[ℂ] (hookCells T.transpose l a → ℂ),
      IsRightProjection (rowForm (cellPosition T.transpose) ℂ)
        (readingSpace ℂ T.transpose (graphTangentSpace T.transpose) l a) P' ∧
      ∀ v : hookCells T a l → ℂ, P' (v ∘ (transposeEquiv T a l).symm) =
        castLin ℂ (dualMatrix T a l P) v ∘ (transposeEquiv T a l).symm := by
  refine ⟨_, hP.swapCells, fun v ↦ funext fun c ↦ ?_⟩
  obtain ⟨s, rfl⟩ := (transposeEquiv T a l).surjective c
  rw [Function.comp_apply, Equiv.symm_apply_apply, castLin_apply]
  let e : hookCells T a l ≃ hookCells (swapInputs T.transpose) l a :=
    (transposeEquiv T a l).trans (swapCells (swapInputs T.transpose) l a).symm
  refine (Fintype.sum_equiv e _ (fun c ↦
    (P.entry (cellPosition _ (e s)) (cellPosition _ c) : ℂ) * v (e.symm c)) fun t ↦ ?_).symm
  rw [e.symm_apply_apply]
  rfl

/-- The operator `Q_{U,a}`. It is the right projection onto the row space if `P` is the right
projection for the triple that is obtained by transposition and by the exchange of the inputs. -/
theorem isRightProjection_stageTable (hOne : LR.coefficient T.left T.right T.output = 1)
    (hN : ∀ r, (T.diagram r).colLen 0 ≤ N) {P : Table}
    (hP : IsReadingTable (swapInputs T.transpose) l a P) :
    IsRightProjection (rowForm (rowPosition (N := N)) ℂ)
      (rowSpace ℂ T (graphTangentSpace T) N l (a + 1)) ((stageTable T N a l P).toEnd N) := by
  obtain ⟨P', hP', hPv⟩ := exists_isRightProjection_transpose hP
  set J := readingShift T a l ℂ
  have hX' : (readingSpace ℂ T.transpose (graphTangentSpace T.transpose) l a).comap J.toLinearMap =
      (rowForm (cellPosition T (a := a) (l := l)) ℂ).orthogonal
        (readingSpace ℂ T (graphTangentSpace T) a l) :=
    Submodule.ext (readingShift_mem_readingSpace_iff a l hOne)
  have hX : (readingSpace ℂ T (graphTangentSpace T) a l).map J.toLinearMap =
      (rowForm (cellPosition T.transpose (a := l) (l := a)) ℂ).orthogonal
        (readingSpace ℂ T.transpose (graphTangentSpace T.transpose) l a) := by
    ext w
    rw [← readingShift_symm_mem_readingSpace_iff a l hOne w]
    exact Submodule.mem_map_equiv _
  have h := IsRightProjection.of_dual (rowForm_nondegenerate cellPosition_injective ℂ)
    (rowForm_nondegenerate cellPosition_injective ℂ) J hX' hX hP'
  rw [Table.toEnd, matrix_stageTable hN, ← sub_sub_cancel (1 : Matrix _ _ ℤ) (_ * hookShift T a l)]
  refine isRightProjection_rowSpace_matrix ℂ _ hN ?_
  convert h using 1
  rw [castLin_sub, castLin_one, castLin_mul, castLin_mul]
  congr 1
  refine LinearMap.ext fun v ↦ funext fun s ↦ ?_
  have hJ : J v = castLin ℂ (hookShift T a l) v ∘ (transposeEquiv T a l).symm := rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hJ, hPv]
  exact Fintype.sum_equiv (transposeEquiv T a l) _ _ fun t ↦ by simp

/-- The matrix `ρ R ι` has the entries of the right projection onto the space of readings if `R` is
the right projection onto the row space. -/
theorem isReadingTable_returnTable (hN : ∀ r, (T.diagram r).colLen 0 ≤ N) {R : Table}
    (hR : IsRightProjection (rowForm (rowPosition (N := N)) ℂ)
      (rowSpace ℂ T (graphTangentSpace T) N l (a + 1)) (R.toEnd N)) :
    IsReadingTable T a l (returnTable T N a l R) := by
  rw [IsReadingTable, show (Matrix.of fun s t : hookCells T a l ↦ (returnTable T N a l R).entry
    (cellPosition T s) (cellPosition T t)) = _ from Matrix.ext (entry_returnTable hN R)]
  exact isRightProjection_readingSpace_matrix ℂ _ hN hR

end Projections

end QtSelection.ContentRule
