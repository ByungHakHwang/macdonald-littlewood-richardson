import QtSelection.ContentRule.Occupied
import QtSelection.SelectedCells

/-!
# The content rule

The rule takes a triple of diagrams and an integer matrix for every hook,
indexed by the cells of this hook. It occupies some of these cells and selects
the input cells that are not occupied and the output cells that are occupied.
-/

namespace QtSelection

/-- Simultaneous transposition of the three diagrams. -/
def DiagramTriple.transpose (T : DiagramTriple) : DiagramTriple :=
  ⟨T.left.transpose, T.right.transpose, T.output.transpose⟩

namespace ContentRule

open Matrix

/-- A cell together with its diagram. -/
abbrev Cell := Role × (ℕ × ℕ)

/-- The content of a cell is its column minus its row. -/
def content (s : Cell) : ℤ := (s.2.2 : ℤ) - s.2.1

/-- The cells of hook `(a,l)` in the three diagrams. -/
def hookCells (T : DiagramTriple) (a l : ℕ) : Finset Cell :=
  T.taggedCells.filter fun s ↦ hook (T.diagram s.1) s.2 = (a, l)

/-- The matrix of the hook `(a,l)`. -/
def hookMatrix (T : DiagramTriple) (P : Cell → Cell → ℤ) (a l : ℕ) :
    Matrix (hookCells T a l) (hookCells T a l) ℤ := .of fun s t ↦ P s t

/-- Arm minus leg for the diagonal cells of the three diagrams, ordered by row
and then by diagram. -/
def diagonalTerms (T : DiagramTriple) : List ℤ :=
  (List.range (T.left.card + T.right.card + T.output.card)).flatMap fun i ↦
    [Role.left, .right, .output].flatMap fun r ↦
      if (i, i) ∈ T.diagram r then
        [(arm (T.diagram r) (i, i) : ℤ) - leg (T.diagram r) (i, i)] else []

/-- The occupied cells of hook `(a,l)`. -/
def occupiedCells (T : DiagramTriple) (P : Cell → Cell → ℤ) (a l : ℕ) : Finset Cell :=
  (Finset.univ.filter (Occupied (fun s : hookCells T a l ↦ s.1.1) (fun s ↦ content s.1)
    (((a : ℤ) - l) :: diagonalTerms T) (hookMatrix T P a l))).map (.subtype _)

/-- The selected cells are the input cells that are not occupied and the output
cells that are occupied. -/
def contentSelection (T : DiagramTriple) (P : ℕ → ℕ → Cell → Cell → ℤ) : Finset Cell :=
  T.taggedCells.filter fun s ↦
    let h := hook (T.diagram s.1) s.2
    s ∈ occupiedCells T (P h.1 h.2) h.1 h.2 ↔ s.1 = .output

variable {T : DiagramTriple}

theorem mem_hookCells {a l : ℕ} {s : Cell} :
    s ∈ hookCells T a l ↔ s.2 ∈ T.diagram s.1 ∧ hook (T.diagram s.1) s.2 = (a, l) := by
  rw [hookCells, Finset.mem_filter, ← DiagramTriple.mem_taggedCells]

/-- Two cells of one hook in the same diagram with the same content are equal. -/
theorem hookCells_injective {a l : ℕ} (s t : hookCells T a l) (hr : s.1.1 = t.1.1)
    (hc : content s.1 = content t.1) : s = t := by
  obtain ⟨⟨r, i, j⟩, hs⟩ := s
  obtain ⟨⟨r', i', j'⟩, ht⟩ := t
  obtain rfl : r = r' := hr
  have hs := mem_hookCells.mp hs
  have ht := mem_hookCells.mp ht
  simp only [hook, Prod.mk.injEq] at hs ht
  have h₁ := arm_add_column hs.1
  have h₂ := arm_add_column ht.1
  simp only [content] at hc
  have h₃ : i = i' := by
    rcases lt_trichotomy i i' with h | h | h
    · have := (T.diagram r).rowLen_anti i i' h.le
      omega
    · exact h
    · have := (T.diagram r).rowLen_anti i' i h.le
      omega
  subst h₃
  obtain rfl : j = j' := by omega
  rfl

theorem mem_occupiedCells {P : Cell → Cell → ℤ} {a l : ℕ} {s : Cell} (hs : s ∈ hookCells T a l) :
    s ∈ occupiedCells T P a l ↔ Occupied (fun s : hookCells T a l ↦ s.1.1) (fun s ↦ content s.1)
      (((a : ℤ) - l) :: diagonalTerms T) (hookMatrix T P a l) ⟨s, hs⟩ := by
  simp [occupiedCells, hs]

theorem mem_contentSelection {P : ℕ → ℕ → Cell → Cell → ℤ} {a l : ℕ} {s : Cell}
    (hs : s ∈ hookCells T a l) :
    s ∈ contentSelection T P ↔ (s ∈ occupiedCells T (P a l) a l ↔ s.1 = .output) := by
  have h := mem_hookCells.mp hs
  rw [contentSelection, Finset.mem_filter, h.2]
  exact and_iff_right ((T.mem_taggedCells s.1 s.2).mpr h.1)

theorem card_hookCells_role (T : DiagramTriple) (r : Role) (a l : ℕ) :
    ((hookCells T a l).filter fun s ↦ s.1 = r).card = hookMultiplicity (T.diagram r) a l := by
  refine Eq.trans (congrArg Finset.card (Finset.ext fun ⟨r', x⟩ ↦ ?_))
    (Finset.card_map ⟨Prod.mk r, Prod.mk_right_injective r⟩)
  simp only [Finset.mem_filter, mem_hookCells, Finset.mem_map, Function.Embedding.coeFn_mk,
    Prod.mk.injEq, YoungDiagram.mem_cells]
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨x, h, rfl, rfl⟩
  · rintro ⟨x, h, rfl, rfl⟩; exact ⟨h, rfl⟩

theorem card_eq_sum_roles (S : Finset Cell) :
    S.card = (S.filter fun s ↦ s.1 = .left).card + (S.filter fun s ↦ s.1 = .right).card +
      (S.filter fun s ↦ s.1 = .output).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Role.all) fun _ _ ↦ Role.mem_all _]
  simp [Role.all, add_assoc]

theorem card_hookCells (T : DiagramTriple) (a l : ℕ) :
    (hookCells T a l).card = hookMultiplicity T.left a l + hookMultiplicity T.right a l +
      hookMultiplicity T.output a l := by
  rw [card_eq_sum_roles, card_hookCells_role, card_hookCells_role, card_hookCells_role]
  rfl

theorem occupiedCells_subset (T : DiagramTriple) (P : Cell → Cell → ℤ) (a l : ℕ) :
    occupiedCells T P a l ⊆ hookCells T a l := fun s hs ↦ by
  obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hs
  exact t.2

theorem card_occupiedCells {P : Cell → Cell → ℤ} {a l : ℕ} (h₀ : 0 ≤ trace (hookMatrix T P a l))
    (h₁ : trace (hookMatrix T P a l) ≤ (hookCells T a l).card) :
    ((occupiedCells T P a l).card : ℤ) = trace (hookMatrix T P a l) := by
  rw [occupiedCells, Finset.card_map]
  exact card_occupied hookCells_injective _ h₀ (by simpa using h₁)

/-- The signed number of selected cells of a hook is the trace of its matrix
minus the number of input cells of this hook. -/
theorem selectedHookCount_contentSelection {P : ℕ → ℕ → Cell → Cell → ℤ} {a l : ℕ}
    (h₀ : 0 ≤ trace (hookMatrix T (P a l) a l))
    (h₁ : trace (hookMatrix T (P a l) a l) ≤ (hookCells T a l).card) :
    (T.selectedHookCount (contentSelection T P) .output a l : ℤ) -
        T.selectedHookCount (contentSelection T P) .left a l -
        T.selectedHookCount (contentSelection T P) .right a l =
      trace (hookMatrix T (P a l) a l) - hookMultiplicity T.left a l - hookMultiplicity T.right a l := by
  set O := occupiedCells T (P a l) a l with hO
  have hsub : O ⊆ hookCells T a l := occupiedCells_subset T _ a l
  have hmem (r : Role) (s : Cell) : s ∈ (contentSelection T P).filter
      (fun s ↦ s.1 = r ∧ hook (T.diagram r) s.2 = (a, l)) ↔
      s ∈ hookCells T a l ∧ s.1 = r ∧ (s ∈ O ↔ r = .output) := by
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨h, rfl, hh⟩
      have hs : s ∈ hookCells T a l :=
        mem_hookCells.mpr ⟨(T.mem_taggedCells _ _).mp (Finset.mem_filter.mp h).1, hh⟩
      exact ⟨hs, rfl, (mem_contentSelection hs).mp h⟩
    · rintro ⟨hs, rfl, h⟩
      exact ⟨(mem_contentSelection hs).mpr h, rfl, (mem_hookCells.mp hs).2⟩
  have hout : T.selectedHookCount (contentSelection T P) .output a l =
      (O.filter fun s ↦ s.1 = .output).card := by
    refine congrArg Finset.card (Finset.ext fun s ↦ ?_)
    rw [hmem, Finset.mem_filter]
    simp only [iff_true]
    exact ⟨fun h ↦ ⟨h.2.2, h.2.1⟩, fun h ↦ ⟨hsub h.1, h.2, h.1⟩⟩
  have hin (r : Role) (hr : r ≠ .output) : T.selectedHookCount (contentSelection T P) r a l +
      (O.filter fun s ↦ s.1 = r).card = hookMultiplicity (T.diagram r) a l := by
    rw [← card_hookCells_role, ← Finset.card_filter_add_card_filter_not (s := (hookCells T a l).filter
      fun s ↦ s.1 = r) (p := fun s ↦ s ∈ O), add_comm]
    congr 1
    · refine congrArg Finset.card (Finset.ext fun s ↦ ?_)
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨⟨hsub h.1, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩
    · refine congrArg Finset.card (Finset.ext fun s ↦ ?_)
      rw [hmem]
      simp only [Finset.mem_filter, hr, iff_false, and_assoc]
  have hcard : (O.card : ℤ) = trace (hookMatrix T (P a l) a l) := card_occupiedCells h₀ h₁
  have hroles := card_eq_sum_roles O
  have hl := hin .left (by decide)
  have hr := hin .right (by decide)
  simp only [DiagramTriple.diagram_left, DiagramTriple.diagram_right] at hl hr
  omega

end ContentRule

end QtSelection
