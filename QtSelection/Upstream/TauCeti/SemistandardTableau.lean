/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Adapted from TauCetiProject/TauCeti at commit
f6a70c1b68fb4b512b07b51ae3725c4785d8a768.
TauCeti/Combinatorics/Young/SemistandardTableau.lean
TauCeti/Combinatorics/Young/BenderKnuth.lean
Uses the matching declarations vendored by PartitionDivision on Lean 4.35.0.
-/
module
public import PartitionDivision.TauCeti.Combinatorics.Young.BenderKnuth
public import QtSelection.Upstream.TauCeti.YoungDiagram
import Mathlib.Data.Nat.Find

public section

namespace SemistandardYoungTableau

variable {μ : YoungDiagram}

/-- Column strictness, for a cell given by a bound on its column. -/
theorem col_strict_of_lt_rowLen (T : SemistandardYoungTableau μ) {r r' c : ℕ}
    (h : r' < r) (hc : c < μ.rowLen r) : T r' c < T r c :=
  T.col_strict h (YoungDiagram.mem_iff_lt_rowLen.mpr hc)

open Finset in
/-- If some cell in a column at least `j` holds the letter `a`, there is a lowest row `k`
holding such a cell, and no row below `k` holds one. -/
theorem exists_lowestRow_of_exists {T : SemistandardYoungTableau μ} {j a : ℕ}
    (hex : ∃ k c, c < μ.rowLen k ∧ j ≤ c ∧ T k c = a) :
    ∃ k c, c < μ.rowLen k ∧ j ≤ c ∧ T k c = a ∧
      ∀ r, k < r → #{c ∈ range (μ.rowLen r) | j ≤ c ∧ T r c = a} = 0 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.findGreatest
      (fun k => ∃ c, c < μ.rowLen k ∧ j ≤ c ∧ T k c = a) (μ.colLen 0) := ⟨_, rfl⟩
  obtain ⟨k₀, c₀, hc₀, hjc₀, hT₀⟩ := hex
  have hk₀ : k₀ ≤ μ.colLen 0 :=
    (YoungDiagram.lt_colLen_zero_of_mem (YoungDiagram.mem_iff_lt_rowLen.mpr hc₀)).le
  have hspec := Nat.findGreatest_spec
    (P := fun k => ∃ c, c < μ.rowLen k ∧ j ≤ c ∧ T k c = a) hk₀ ⟨c₀, hc₀, hjc₀, hT₀⟩
  rw [← hk] at hspec
  obtain ⟨c, hc, hjc, hTc⟩ := hspec
  refine ⟨k, c, hc, hjc, hTc, fun r hr => ?_⟩
  refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun c' hc' ⟨hjc', hTc'⟩ => ?_)
  have hc' := mem_range.mp hc'
  exact Nat.findGreatest_is_greatest
    (P := fun k => ∃ c, c < μ.rowLen k ∧ j ≤ c ∧ T k c = a) (hk ▸ hr)
    (YoungDiagram.lt_colLen_zero_of_mem (YoungDiagram.mem_iff_lt_rowLen.mpr hc')).le
    ⟨c', hc', hjc', hTc'⟩

/-- A letter at least `i` in a row above row `k` lies in a column at least the number of letters
at most `i` in row `k`: by column strictness, the letter below it is larger than `i`. -/
theorem rowCountLt_le_of_lt (T : SemistandardYoungTableau μ) {r k c i : ℕ} (hr : r < k)
    (hi : i ≤ T r c) : rowCountLt T k (i + 1) ≤ c := by
  refine not_lt.mp fun hlt => ?_
  have hck := hlt.trans_le (T.rowCountLt_le_rowLen k (i + 1))
  have := T.col_strict_of_lt_rowLen hr hck
  have := (T.lt_rowCountLt_iff hck).mp hlt
  omega


end SemistandardYoungTableau
