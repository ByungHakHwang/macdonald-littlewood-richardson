module

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.OfFn

/-!
# Young diagram boundary words

The boundary word of a diagram is specified by the positions of its vertical steps.
Its `i`-th vertical step is preceded by `i` vertical steps and
`m - μ.rowLen i` horizontal steps, with positions and rows indexed from zero.
-/

@[expose] public section

namespace QtSelection.LR.Hive.BoundaryWord

inductive Step
  | horizontal
  | vertical
  deriving DecidableEq

/-- Exchange horizontal and vertical steps. -/
def Step.swap : Step → Step
  | .horizontal => .vertical
  | .vertical => .horizontal

/-- The index of the vertical step associated to row `i`. -/
def verticalPosition (μ : YoungDiagram) (n m : ℕ) (i : Fin n) : Fin (n + m) :=
  ⟨i.val + (m - μ.rowLen i), by have := i.isLt; omega⟩

/-- The index of the horizontal step associated to column `j`, with those
columns read in reverse order along the word. -/
def horizontalPosition (μ : YoungDiagram) (n m : ℕ) (j : Fin m) : Fin (n + m) :=
  ⟨(m - 1 - j.val) + min n (μ.colLen j), by have := j.isLt; omega⟩

variable {μ : YoungDiagram} {n m : ℕ}

theorem verticalPosition_strictMono : StrictMono (verticalPosition μ n m) := by
  intro i j hij
  have h := μ.rowLen_anti i.val j.val hij.le
  change i.val + (m - μ.rowLen i) < j.val + (m - μ.rowLen j)
  omega

theorem horizontalPosition_strictAnti : StrictAnti (horizontalPosition μ n m) := by
  intro i j hij
  have h := μ.colLen_anti i.val j.val hij.le
  change (m - 1 - j.val) + min n (μ.colLen j) < (m - 1 - i.val) + min n (μ.colLen i)
  have hmin := min_le_min_left n h
  omega

theorem verticalPosition_ne_horizontalPosition (hn : μ.colLen 0 ≤ n)
    (hm : μ.rowLen 0 ≤ m) (i : Fin n) (j : Fin m) :
    verticalPosition μ n m i ≠ horizontalPosition μ n m j := by
  have hrow := (μ.rowLen_anti 0 i.val (Nat.zero_le _)).trans hm
  have hcol := (μ.colLen_anti 0 j.val (Nat.zero_le _)).trans hn
  have hj := j.isLt
  intro h
  have hval := congrArg Fin.val h
  change i.val + (m - μ.rowLen i) = (m - 1 - j.val) + min n (μ.colLen j) at hval
  rw [min_eq_right hcol] at hval
  by_cases hc : (i.val, j.val) ∈ μ
  · have hr := YoungDiagram.mem_iff_lt_rowLen.mp hc
    have hc' := YoungDiagram.mem_iff_lt_colLen.mp hc
    omega
  · have hr : ¬ j.val < μ.rowLen i := fun h => hc (YoungDiagram.mem_iff_lt_rowLen.mpr h)
    have hc' : ¬ i.val < μ.colLen j := fun h => hc (YoungDiagram.mem_iff_lt_colLen.mpr h)
    omega

/-- Every position is assigned to exactly one row or column. -/
theorem positions_bijective (hn : μ.colLen 0 ≤ n) (hm : μ.rowLen 0 ≤ m) :
    Function.Bijective (Sum.elim (verticalPosition μ n m) (horizontalPosition μ n m)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
  intro p q heq
  rcases p with i | j <;> rcases q with i' | j'
  · exact congrArg Sum.inl (verticalPosition_strictMono.injective heq)
  · exact (verticalPosition_ne_horizontalPosition hn hm i j' heq).elim
  · exact (verticalPosition_ne_horizontalPosition hn hm i' j heq.symm).elim
  · exact congrArg Sum.inr (horizontalPosition_strictAnti.injective heq)

/-- The letter at a position of the rectangle path. -/
noncomputable def letter (μ : YoungDiagram) (n m : ℕ) (p : Fin (n + m)) : Step :=
  if ∃ i, verticalPosition μ n m i = p then .vertical else .horizontal

@[simp] theorem letter_verticalPosition (i : Fin n) :
    letter μ n m (verticalPosition μ n m i) = .vertical := by
  simp [letter, show ∃ j, verticalPosition μ n m j = verticalPosition μ n m i from ⟨i, rfl⟩]

@[simp] theorem letter_horizontalPosition (hn : μ.colLen 0 ≤ n) (hm : μ.rowLen 0 ≤ m)
    (j : Fin m) : letter μ n m (horizontalPosition μ n m j) = .horizontal := by
  simp [letter, show ¬ ∃ i, verticalPosition μ n m i = horizontalPosition μ n m j from
    fun ⟨i, h⟩ => (verticalPosition_ne_horizontalPosition hn hm i j) h]

/-- The word of the padded `n`-row, `m`-column diagram. -/
noncomputable def word (μ : YoungDiagram) (n m : ℕ) : List Step :=
  List.ofFn (letter μ n m)

@[simp] theorem length_word : (word μ n m).length = n + m := by simp [word]

/-- Reverse an index and view it in the rectangle with swapped side lengths. -/
def reversePosition {n m : ℕ} (p : Fin (n + m)) : Fin (m + n) :=
  Fin.cast (Nat.add_comm n m) p.rev

@[simp] theorem reversePosition_apply_apply (p : Fin (n + m)) :
    reversePosition (n := m) (m := n) (reversePosition (n := n) (m := m) p) = p := by
  apply Fin.ext
  simp only [reversePosition, Fin.val_cast, Fin.val_rev]
  have := p.isLt
  omega

theorem reversePosition_horizontalPosition (hn : μ.colLen 0 ≤ n) (j : Fin m) :
    reversePosition (n := n) (m := m) (horizontalPosition μ n m j) =
      verticalPosition μ.transpose m n j := by
  apply Fin.ext
  have hc := (μ.colLen_anti 0 j.val (Nat.zero_le _)).trans hn
  have hj := j.isLt
  simp only [reversePosition, Fin.val_cast, Fin.val_rev, horizontalPosition, verticalPosition,
    YoungDiagram.rowLen_transpose, min_eq_right hc]
  omega

theorem reversePosition_verticalPosition (hm : μ.rowLen 0 ≤ m) (i : Fin n) :
    reversePosition (n := n) (m := m) (verticalPosition μ n m i) =
      horizontalPosition μ.transpose m n i := by
  have ht : μ.transpose.colLen 0 ≤ m := by simpa using hm
  have h := reversePosition_horizontalPosition (μ := μ.transpose) (m := n) ht i
  rw [YoungDiagram.transpose_transpose] at h
  rw [← h, reversePosition_apply_apply]

theorem swap_letter_reversePosition (hn : μ.colLen 0 ≤ n) (hm : μ.rowLen 0 ≤ m)
    (p : Fin (n + m)) : (letter μ n m p).swap =
      letter μ.transpose m n (reversePosition (n := n) (m := m) p) := by
  have ht₁ : μ.transpose.colLen 0 ≤ m := by simpa using hm
  have ht₂ : μ.transpose.rowLen 0 ≤ n := by simpa using hn
  obtain ⟨i | j, rfl⟩ := (positions_bijective hn hm).surjective p
  · change (letter _ _ _ (verticalPosition _ _ _ _)).swap =
      letter _ _ _ (reversePosition (n := n) (m := m) (verticalPosition μ n m i))
    rw [letter_verticalPosition, reversePosition_verticalPosition hm,
      letter_horizontalPosition ht₁ ht₂]
    rfl
  · change (letter _ _ _ (horizontalPosition _ _ _ _)).swap =
      letter _ _ _ (reversePosition (n := n) (m := m) (horizontalPosition μ n m j))
    rw [letter_horizontalPosition hn hm, reversePosition_horizontalPosition hn,
      letter_verticalPosition]
    rfl

/-- Exchanging the two letters of the word of `μ` and reversing the result gives the word
of the transpose of `μ`. -/
theorem reverse_swap_word (hn : μ.colLen 0 ≤ n) (hm : μ.rowLen 0 ≤ m) :
    ((word μ n m).map Step.swap).reverse = word μ.transpose m n := by
  apply List.ext_getElem
  · simp [Nat.add_comm]
  · intro i hi₁ hi₂
    simp only [List.getElem_reverse, List.getElem_map, List.length_map, word, List.length_ofFn,
      List.getElem_ofFn]
    convert swap_letter_reversePosition hn hm
      (reversePosition (n := m) (m := n) ⟨i, by simpa only [length_word] using hi₂⟩) using 3
    · apply Fin.ext
      simp only [reversePosition, Fin.val_cast, Fin.val_rev]
      omega
    · rw [reversePosition_apply_apply]

/-- Write each horizontal run followed by its vertical step, then the
horizontal run after the last row. This form of the word takes the weakly
decreasing row lengths as input. -/
def gapWord : ℕ → (ℕ → ℕ) → ℕ → List Step
  | 0, _, m => List.replicate m .horizontal
  | n + 1, row, m => List.replicate (m - row 0) .horizontal ++
      .vertical :: gapWord n (fun i => row (i + 1)) (row 0)

end QtSelection.LR.Hive.BoundaryWord
