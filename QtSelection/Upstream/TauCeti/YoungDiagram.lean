/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Adapted from TauCetiProject/TauCeti at commit
f6a70c1b68fb4b512b07b51ae3725c4785d8a768,
TauCeti/Combinatorics/Young/Diagram.lean.
Uses the matching declarations vendored by PartitionDivision on Lean 4.35.0.
-/
module
public import PartitionDivision.TauCeti.Combinatorics.Young.Diagram

public section
namespace YoungDiagram

/-- A row of a Young diagram is nonempty exactly when it is one of the rows of the diagram, that
is, when it lies above the end of the first column. -/
theorem rowLen_pos_iff {μ : YoungDiagram} {i : ℕ} : 0 < μ.rowLen i ↔ i < μ.colLen 0 :=
  -- both sides say that the cell `(i, 0)` lies in the diagram
  mem_iff_lt_rowLen.symm.trans mem_iff_lt_colLen

/-- A row of a Young diagram is empty exactly when it lies past the last row, that is, at or
below the end of the first column. -/
theorem rowLen_eq_zero_iff {μ : YoungDiagram} {i : ℕ} : μ.rowLen i = 0 ↔ μ.colLen 0 ≤ i := by
  rw [← Nat.not_lt, ← rowLen_pos_iff, Nat.not_lt, Nat.le_zero]


end YoungDiagram
