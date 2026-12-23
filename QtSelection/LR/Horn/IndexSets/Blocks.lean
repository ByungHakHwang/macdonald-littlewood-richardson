module

public import QtSelection.LR.Horn.IndexSets
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Index sets with a terminal block of chosen positions -/

public section

namespace QtSelection.LR.Horn

/-- Enlarge the ambient index set by a terminal block of unchosen positions. -/
def padRight {g : ℕ} (X : Finset (Fin g)) (block : ℕ) : Finset (Fin (g + block)) :=
  X.map (Fin.castAddEmb block)

@[simp] theorem card_padRight {g : ℕ} (X : Finset (Fin g)) (block : ℕ) :
    (padRight X block).card = X.card :=
  Finset.card_map _

private theorem position_padRight {g : ℕ} (X : Finset (Fin g)) (block : ℕ) (i : Fin X.card) :
    position (padRight X block) (Fin.cast (card_padRight X block).symm i) =
      Fin.castAdd block (position X i) := by
  have hmem : ∀ j : Fin X.card, Fin.castAdd block (position X j) ∈ padRight X block :=
    fun j => Finset.mem_map.mpr ⟨position X j, position_mem X j, rfl⟩
  have he := Finset.orderEmbOfFin_unique (card_padRight X block) hmem
    ((Fin.castAddOrderEmb block).strictMono.comp (position X).strictMono)
  calc
    position (padRight X block) (Fin.cast (card_padRight X block).symm i) =
        (padRight X block).orderEmbOfFin (card_padRight X block) i := by
      unfold position
      exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    _ = _ := congrFun he.symm i

/-- Positions beyond the final chosen index do not change the partition. -/
theorem pi_padRight {g : ℕ} (X : Finset (Fin g)) (block : ℕ) :
    pi (padRight X block) = pi X := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  have hrow : (pi (padRight X block)).rowLen i = (pi X).rowLen i := by
    by_cases hi : i < X.card
    · let row : Fin X.card := ⟨i, hi⟩
      let padded := Fin.cast (card_padRight X block).symm row
      have hrev : padded.rev = Fin.cast (card_padRight X block).symm row.rev := by
        apply Fin.ext
        simp [padded]
      change (pi (padRight X block)).rowLen padded.val = (pi X).rowLen row.val
      rw [rowLen_pi, hrev, position_padRight, rowLen_pi, Fin.val_castAdd, Fin.val_cast]
    · have hpad : (padRight X block).card ≤ i := by
        rwa [card_padRight, ← not_lt]
      rw [rowLen_pi_eq_zero _ hpad, rowLen_pi_eq_zero _ (le_of_not_gt hi)]
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, hrow]

/-- Adjoin every position in a new terminal block to the chosen positions. -/
def appendChosen {g : ℕ} (X : Finset (Fin g)) (block : ℕ) : Finset (Fin (g + block)) :=
  X.map (Fin.castAddEmb block) ∪ (Finset.univ : Finset (Fin block)).map (Fin.natAddEmb g)

/-- The original positions and the appended terminal block are disjoint. -/
theorem disjoint_appendChosen_blocks {g : ℕ} (X : Finset (Fin g)) (block : ℕ) :
    Disjoint (X.map (Fin.castAddEmb block))
      ((Finset.univ : Finset (Fin block)).map (Fin.natAddEmb g)) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hi
  obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hj
  have hval := congrArg Fin.val (hx.trans hy.symm)
  change x.val = g + y.val at hval
  omega

@[simp] theorem card_appendChosen {g : ℕ} (X : Finset (Fin g)) (block : ℕ) :
    (appendChosen X block).card = X.card + block := by
  rw [appendChosen, Finset.card_union_of_disjoint (disjoint_appendChosen_blocks X block),
    Finset.card_map, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private def appendChosenPositions {g : ℕ} (X : Finset (Fin g)) (block : ℕ) :
    Fin (X.card + block) → Fin (g + block) :=
  Fin.addCases (fun i => Fin.castAdd block (position X i)) (fun j => Fin.natAdd g j)

private theorem appendChosenPositions_mem {g : ℕ} (X : Finset (Fin g)) (block : ℕ)
    (i : Fin (X.card + block)) : appendChosenPositions X block i ∈ appendChosen X block := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [appendChosenPositions, Fin.addCases_left, appendChosen]
    exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨position X j, position_mem X j, rfl⟩)
  · intro j
    rw [appendChosenPositions, Fin.addCases_right, appendChosen]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)

private theorem appendChosenPositions_strictMono {g : ℕ} (X : Finset (Fin g)) (block : ℕ) :
    StrictMono (appendChosenPositions X block) := by
  intro i j
  refine Fin.addCases ?_ ?_ i
  · intro a
    refine Fin.addCases ?_ ?_ j
    · intro b h
      simp only [appendChosenPositions, Fin.addCases_left]
      exact (Fin.castAddOrderEmb block).strictMono ((position X).strictMono h)
    · intro b _
      simp only [appendChosenPositions, Fin.addCases_left, Fin.addCases_right,
        Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
      have h := (position X a).isLt
      omega
  · intro a
    refine Fin.addCases ?_ ?_ j
    · intro b h
      have h' : X.card + a.val < b.val := h
      have hb := b.isLt
      omega
    · intro b h
      simp only [appendChosenPositions, Fin.addCases_right]
      exact (Fin.natAddOrderEmb g).strictMono ((Fin.natAdd_lt_natAdd_iff X.card).mp h)

private theorem position_appendChosen {g : ℕ} (X : Finset (Fin g)) (block : ℕ)
    (i : Fin (X.card + block)) :
    position (appendChosen X block) (Fin.cast (card_appendChosen X block).symm i) =
      appendChosenPositions X block i := by
  have he := Finset.orderEmbOfFin_unique (card_appendChosen X block)
    (appendChosenPositions_mem X block) (appendChosenPositions_strictMono X block)
  calc
    position (appendChosen X block) (Fin.cast (card_appendChosen X block).symm i) =
        (appendChosen X block).orderEmbOfFin (card_appendChosen X block) i := by
      unfold position
      exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    _ = _ := congrFun he.symm i

/-- The appended positions give initial rows of the full available width. -/
theorem rowLen_pi_appendChosen_front {g block i : ℕ} (X : Finset (Fin g)) (hi : i < block) :
    (pi (appendChosen X block)).rowLen i = g - X.card := by
  have hib : i < (appendChosen X block).card := by rw [card_appendChosen]; omega
  let row : Fin (appendChosen X block).card := ⟨i, hib⟩
  let j : Fin block := ⟨block - (i + 1), by omega⟩
  have hreversed : row.rev =
      Fin.cast (card_appendChosen X block).symm (Fin.natAdd X.card j) := by
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_cast, Fin.val_natAdd, row, j, card_appendChosen]
    omega
  change (pi (appendChosen X block)).rowLen row.val = _
  rw [rowLen_pi, hreversed, position_appendChosen, appendChosenPositions, Fin.addCases_right]
  simp only [Fin.val_natAdd, Fin.val_cast]
  omega

/-- After the new rows, the original Young diagram is unchanged. -/
theorem rowLen_pi_appendChosen_tail {g : ℕ} (X : Finset (Fin g)) (block i : ℕ) :
    (pi (appendChosen X block)).rowLen (block + i) = (pi X).rowLen i := by
  by_cases hi : i < X.card
  · have hib : block + i < (appendChosen X block).card := by rw [card_appendChosen]; omega
    let row : Fin (appendChosen X block).card := ⟨block + i, hib⟩
    let j : Fin X.card := ⟨i, hi⟩
    have hreversed : row.rev = Fin.cast (card_appendChosen X block).symm (Fin.castAdd block j.rev) := by
      apply Fin.ext
      simp only [Fin.val_rev, Fin.val_cast, Fin.val_castAdd, row, j, card_appendChosen]
      omega
    change (pi (appendChosen X block)).rowLen row.val = (pi X).rowLen j.val
    rw [rowLen_pi, hreversed, position_appendChosen, appendChosenPositions, Fin.addCases_left,
      rowLen_pi, Fin.val_cast, Fin.val_castAdd, Fin.val_castAdd]
  · have hib : (appendChosen X block).card ≤ block + i := by rw [card_appendChosen]; omega
    rw [rowLen_pi_eq_zero _ hib, rowLen_pi_eq_zero _ (le_of_not_gt hi)]

private theorem rowLen_transpose_pi_eq_zero {g i : ℕ} (X : Finset (Fin g)) (hi : Xᶜ.card ≤ i) :
    (pi X).transpose.rowLen i = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro h
  have hmem : (i, 0) ∈ (pi X).transpose := YoungDiagram.mem_iff_lt_rowLen.mpr h
  rw [YoungDiagram.mem_transpose] at hmem
  obtain ⟨_, hj, _⟩ := (mem_pi X).mp hmem
  omega

private theorem rowLen_pi_appendChosen_compl {g : ℕ} (X : Finset (Fin g))
    (block i : ℕ) :
    (pi (appendChosen Xᶜ block)).rowLen i =
      (rectangularComplement (Xᶜ.card + block) X.card (pi X).transpose).rowLen i := by
  by_cases hfront : i < block
  · rw [rowLen_pi_appendChosen_front _ hfront]
    let row : Fin (Xᶜ.card + block) := ⟨i, by omega⟩
    change g - Xᶜ.card = _root_.YoungDiagram.rowLen _ row.val
    rw [rowLen_rectangularComplement, rowLen_transpose_pi_eq_zero]
    · have htotal : X.card + Xᶜ.card = g := by
        rw [Finset.card_add_card_compl, Fintype.card_fin]
      omega
    · simp only [Fin.val_rev, row]
      omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hfront)
    rw [rowLen_pi_appendChosen_tail]
    by_cases htail : j < Xᶜ.card
    · rw [pi_compl_eq_rectangularComplement_transpose]
      let orig : Fin Xᶜ.card := ⟨j, htail⟩
      let next : Fin (Xᶜ.card + block) := ⟨block + j, by omega⟩
      change (rectangularComplement Xᶜ.card X.card (pi X).transpose).rowLen orig.val =
        (rectangularComplement (Xᶜ.card + block) X.card (pi X).transpose).rowLen next.val
      rw [rowLen_rectangularComplement, rowLen_rectangularComplement]
      have hval : orig.rev.val = next.rev.val := by
        simp only [Fin.val_rev, orig, next]
        omega
      rw [hval]
    · rw [rowLen_pi_eq_zero _ (le_of_not_gt htail), rowLen_rectangularComplement_eq_zero]
      omega

/-- Adding chosen positions at the end of a complementary index set adds
full width rows to the transposed rectangular complement. -/
theorem pi_appendChosen_compl_eq_rectangularComplement {g : ℕ} (X : Finset (Fin g)) (block : ℕ) :
    pi (appendChosen Xᶜ block) =
      rectangularComplement (Xᶜ.card + block) X.card (pi X).transpose := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen,
    rowLen_pi_appendChosen_compl]

/-- The input identity is independent of the size of the unused terminal block. -/
theorem pi_padRight_appendChosen_compl {g : ℕ} (X : Finset (Fin g)) (block unused : ℕ) :
    pi (padRight (appendChosen Xᶜ block) unused) =
      rectangularComplement (Xᶜ.card + block) X.card (pi X).transpose := by
  rw [pi_padRight, pi_appendChosen_compl_eq_rectangularComplement]

/-- The complements of `I` and `J` with their terminal blocks of chosen positions
and the complement of `K` have the common cardinality `r₁ + r₂ - |I| - |J|`.
The two inputs are written with their unused terminal positions omitted. -/
theorem card_twoBlockComplements {r₁ r₂ : ℕ} (I : Finset (Fin r₁)) (J : Finset (Fin r₂))
    (K : Finset (Fin (r₁ + r₂))) (hK : K.card = I.card + J.card) :
    (appendChosen Iᶜ (r₂ - J.card)).card = r₁ + r₂ - I.card - J.card ∧
      (appendChosen Jᶜ (r₁ - I.card)).card = r₁ + r₂ - I.card - J.card ∧
      Kᶜ.card = r₁ + r₂ - I.card - J.card := by
  have hI : I.card ≤ r₁ := by simpa only [Fintype.card_fin] using Finset.card_le_univ I
  have hJ : J.card ≤ r₂ := by simpa only [Fintype.card_fin] using Finset.card_le_univ J
  simp only [card_appendChosen, Finset.card_compl, Fintype.card_fin]
  omega

/-- The diagrams of the three complemented index sets are rectangular complements
of the transposed diagrams of `I`, `J`, and `K`. A terminal block of unchosen
indices restores the full ambient set at each input. -/
theorem twoBlockComplement_shapes {r₁ r₂ : ℕ} (I : Finset (Fin r₁)) (J : Finset (Fin r₂))
    (K : Finset (Fin (r₁ + r₂))) (hK : K.card = I.card + J.card) :
    let t := r₁ + r₂ - I.card - J.card
    pi (padRight (appendChosen Iᶜ (r₂ - J.card)) J.card) =
      rectangularComplement t I.card (pi I).transpose ∧
    pi (padRight (appendChosen Jᶜ (r₁ - I.card)) I.card) =
      rectangularComplement t J.card (pi J).transpose ∧
    pi Kᶜ = rectangularComplement t (I.card + J.card) (pi K).transpose := by
  dsimp
  obtain ⟨hI, hJ, hL⟩ := card_twoBlockComplements I J K hK
  simp only [card_appendChosen] at hI hJ
  simp [pi_padRight_appendChosen_compl, pi_compl_eq_rectangularComplement_transpose,
    hI, hJ, hL, hK]

end QtSelection.LR.Horn
