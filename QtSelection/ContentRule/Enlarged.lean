import QtSelection.ContentRule.UnionArc
import QtSelection.ContentRule.SchurResidue

/-!
# Added rows and stretched column lengths

We add full rows to the three diagrams of a triple, attach three lists of integers to the
columns, and compare vectors on the rows of a triple with vectors on the rows of a triple
whose column lengths are about `M ^ 2` times as large.
-/

noncomputable section

namespace QtSelection.ContentRule

open Filter

/-- The triple with `h` rows of length `d` added at the top of the inputs and `2 h` such rows
at the top of the output. It is the complement of a complement in larger rectangles. -/
def enlargedTriple (d n h : ℕ) (T : DiagramTriple) : DiagramTriple :=
  complementTriple d (n + h) (n + h) (complementTriple d n n T)

/-- The column lengths of the inputs and the numbers `n - c` for the column lengths `c` of the
output, in weakly decreasing order. -/
def columnLists (d : ℕ) (n : ℤ) (T : DiagramTriple) (shift : Role → ℤ → ℤ) : EntryLists d where
  n := n
  entry
    | .left => fun p ↦ T.left.colLen p
    | .right => fun p ↦ T.right.colLen p
    | .output => fun p ↦ n - T.output.colLen p.rev
  shift := shift

/-- Every small change of the column lengths that preserves equalities and the additivity of the
numbers of cells keeps the Littlewood–Richardson coefficient of large multiples positive. -/
def IsFlexible (d : ℕ) (U : DiagramTriple) : Prop :=
  ∀ a : Role → Fin d → ℤ,
    (∀ r (p q : Fin d), (U.diagram r).colLen p = (U.diagram r).colLen q → a r p = a r q) →
    ∑ p, a .output p = ∑ p, a .left p + ∑ p, a .right p →
    ∀ᶠ k : ℕ in atTop, ∃ S : DiagramTriple, (∀ r, (S.diagram r).rowLen 0 ≤ d) ∧
      (∀ r (p : Fin d), ((S.diagram r).colLen p : ℤ) = k * (U.diagram r).colLen p + a r p) ∧
      0 < LR.coefficient S.left S.right S.output

/-- The stretched leg `M ^ 2 (l + 1 / 2)` for even `M`. -/
def stretchedLeg (l M : ℕ) : ℕ := M ^ 2 * l + M ^ 2 / 2

/-- The value at the row `i` is repeated at the rows `i'` with
`M ^ 2 (i - 1 / 4) ≤ i' < M ^ 2 (i + 3 / 4)`. -/
def stretchRows (M N : ℕ) : (Role × Fin N → ℂ) →ₗ[ℂ] (Role × Fin (M ^ 2 * N) → ℂ) where
  toFun w p := if h : (p.2 + M ^ 2 / 4) / M ^ 2 < N then w (p.1, ⟨_, h⟩) else 0
  map_add' v w := funext fun p ↦ by
    by_cases h : (p.2 + M ^ 2 / 4) / M ^ 2 < N <;> simp [h]
  map_smul' c w := funext fun p ↦ by
    by_cases h : (p.2 + M ^ 2 / 4) / M ^ 2 < N <;> simp [h]

/-- The values at the rows `M ^ 2 (i + 1 / 4)`. -/
def sampleRows (M N : ℕ) : (Role × Fin (M ^ 2 * N) → ℂ) →ₗ[ℂ] (Role × Fin N → ℂ) where
  toFun z p := if h : M ^ 2 * p.2 + M ^ 2 / 4 < M ^ 2 * N then z (p.1, ⟨_, h⟩) else 0
  map_add' v w := funext fun p ↦ by
    by_cases h : M ^ 2 * p.2 + M ^ 2 / 4 < M ^ 2 * N <;> simp [h]
  map_smul' c w := funext fun p ↦ by
    by_cases h : M ^ 2 * p.2 + M ^ 2 / 4 < M ^ 2 * N <;> simp [h]

/-- The vectors whose three first values are equal and whose values vanish at the last of the
rows `i < n - l` of the inputs and `i < 2 n - l` of the output and at all later rows. -/
def framedVectors (n l N : ℕ) : Submodule ℂ (Role × Fin N → ℂ) where
  carrier := {w | (∀ (i : Fin N) r r', i.val = 0 → w (r, i) = w (r', i)) ∧
    ∀ r (i : Fin N), rectangleHeight n n r ≤ i + l + 1 → w (r, i) = 0}
  zero_mem' := ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  add_mem' hv hw := ⟨fun i r r' h ↦ congrArg₂ (· + ·) (hv.1 i r r' h) (hw.1 i r r' h),
    fun r i h ↦ (congrArg₂ (· + ·) (hv.2 r i h) (hw.2 r i h)).trans (add_zero 0)⟩
  smul_mem' c _ hw := ⟨fun i r r' h ↦ congrArg (c * ·) (hw.1 i r r' h),
    fun r i h ↦ (congrArg (c * ·) (hw.2 r i h)).trans (mul_zero c)⟩

/-- The reflection `(R w) i = u - w (n - l - 1 - i)`, where `u` is the first value of `w` and
`n` is replaced by `2 n` for the output. -/
def reflectRows (n l N : ℕ) : (Role × Fin N → ℂ) →ₗ[ℂ] (Role × Fin N → ℂ) where
  toFun w p := if h : p.2 + l < rectangleHeight n n p.1 ∧ rectangleHeight n n p.1 ≤ N then
    w (.output, ⟨0, by omega⟩) - w (p.1, ⟨rectangleHeight n n p.1 - l - 1 - p.2, by omega⟩) else 0
  map_add' v w := funext fun p ↦ by
    by_cases h : p.2 + l < rectangleHeight n n p.1 ∧ rectangleHeight n n p.1 ≤ N
    · simp only [Pi.add_apply, dite_eq_left h]; ring
    · simp only [Pi.add_apply, dite_eq_right h, add_zero]
  map_smul' c w := funext fun p ↦ by
    by_cases h : p.2 + l < rectangleHeight n n p.1 ∧ rectangleHeight n n p.1 ≤ N
    · simp only [Pi.smul_apply, dite_eq_left h, smul_eq_mul, RingHom.id_apply]; ring
    · simp only [Pi.smul_apply, dite_eq_right h, smul_zero]

end QtSelection.ContentRule
