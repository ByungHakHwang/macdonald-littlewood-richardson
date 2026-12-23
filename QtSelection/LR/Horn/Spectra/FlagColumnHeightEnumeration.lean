import Mathlib.Combinatorics.Young.YoungDiagram

/-!
# Enumerating columns by consecutive row gaps

The columns of height `i + 1` are the interval starting at the next
row's length and ending at the current row's length. This identifies
repeated prefix slots indexed by row gaps with the diagram's columns.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {p : ℕ} {μ : YoungDiagram}

/-- Prefix slots of each positive height, with multiplicities given by
the differences of the successive row lengths. -/
abbrev RowGapPrefixSlots (μ : YoungDiagram) (p : ℕ) :=
  Σ i : Fin p, Fin (μ.rowLen i - μ.rowLen (i.val + 1))

private def rowGapColumn (s : RowGapPrefixSlots μ p) : Fin (μ.rowLen 0) :=
  ⟨μ.rowLen (s.1.val+1) + s.2.val, by
    have hs := s.2.isLt
    have htop := μ.rowLen_anti 0 s.1.val s.1.val.zero_le
    omega⟩

private theorem colLen_rowGapColumn (s : RowGapPrefixSlots μ p) :
    μ.colLen (rowGapColumn s) = s.1.val+1 := by
  have hrow : (rowGapColumn s).val < μ.rowLen s.1.val := by
    dsimp [rowGapColumn]
    have hs := s.2.isLt
    omega
  have hlo := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hrow)
  have hup : μ.colLen (rowGapColumn s) ≤ s.1.val+1 := by
    by_contra! hlt
    have hnext := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
    change μ.rowLen (s.1.val+1) + s.2.val < μ.rowLen (s.1.val+1) at hnext
    omega
  omega

/-- The slots of height `i + 1` are in bijection with all columns of
that height, and their disjoint union is the whole diagram's width. -/
def rowGapPrefixSlotsEquiv (h : μ.colLen 0 ≤ p) : RowGapPrefixSlots μ p ≃ Fin (μ.rowLen 0) := by
  refine Equiv.ofBijective rowGapColumn ⟨?_,?_⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩ heq
    have hcol := congrArg (fun x : Fin (μ.rowLen 0) ↦ μ.colLen x.val) heq
    simp only [colLen_rowGapColumn] at hcol
    have hij : i = j := Fin.ext (by omega)
    subst j
    have hab := congrArg Fin.val heq
    change μ.rowLen (i.val+1) + a.val = μ.rowLen (i.val+1) + b.val at hab
    have hab' : a = b := Fin.ext (by omega)
    subst b
    rfl
  · intro j
    have hlo : 0 < μ.colLen j :=
      YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt)
    have hhi : μ.colLen j ≤ p := (μ.colLen_anti 0 j.val j.val.zero_le).trans h
    let i : Fin p := ⟨μ.colLen j - 1, by omega⟩
    have hi : i.val + 1 = μ.colLen j := by
      change μ.colLen j - 1 + 1 = μ.colLen j
      omega
    have hlo' : μ.rowLen (i.val+1) ≤ j.val := by
      by_contra! hlt
      have hbad := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)
      omega
    have hhi' : j.val < μ.rowLen i.val := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : i.val < μ.colLen j))
    let a : Fin (μ.rowLen i - μ.rowLen (i.val+1)) := ⟨j.val - μ.rowLen (i.val+1), by omega⟩
    refine ⟨⟨i,a⟩, Fin.ext ?_⟩
    change μ.rowLen (i.val+1) + (j.val - μ.rowLen (i.val+1)) = j.val
    omega

theorem colLen_rowGapPrefixSlotsEquiv (h : μ.colLen 0 ≤ p) (s : RowGapPrefixSlots μ p) :
    μ.colLen (rowGapPrefixSlotsEquiv h s) = s.1.val+1 :=
  colLen_rowGapColumn s

end QtSelection.LR.Horn
