import QtSelection.ContentRule.ArcTangents
import QtSelection.ContentRule.Enlarged
import QtSelection.ContentRule.ResidualArc
import QtSelection.ContentRule.RowPairing

/-!
# Row spaces of complements

Let the Littlewood–Richardson coefficient of a triple of diagrams be one. We compare the row
spaces of its graph tangent space at the leg `l` with those of the complements in rectangles
with rows of length `d`. The values of corresponding vectors at opposite rows have a constant
sum. If in each rectangle the first `l + 1` rows are full and the last `l + 1` rows are
empty, then the reflection of the rows maps the row spaces of the triple onto those of its
complement. The reflection is an involution on the framed vectors, and it exchanges the two
arguments of the form `E`.
-/

noncomputable section

namespace QtSelection.ContentRule

open Finset Geometry Geometry.MonomialTangent Geometry.Replication

section RowSpaces

variable {T U : DiagramTriple}

/-- The values of a vector of a row space and of a suitable vector of the row space of the
complement have a constant sum at opposite rows. -/
theorem exists_mem_rowSpace_complementTriple
    (hOne : LR.coefficient T.left T.right T.output = 1) {d a b l j N : ℕ}
    (hd : ∀ r, (T.diagram r).rowLen 0 ≤ d)
    (hn : ∀ r, (T.diagram r).colLen 0 ≤ rectangleHeight a b r) (hla : l < a) (hlb : l < b)
    (hN : a + b ≤ N) (hj : 1 ≤ j) (hjd : j ≤ d) {w : Role × Fin N → ℂ}
    (hw : w ∈ rowSpace ℂ T (graphTangentSpace T) N l j) (u : ℂ)
    (hu : d - T.output.rowLen l < j → ∀ i : Fin N, i.val = 0 → w (.output, i) = u) :
    ∃ w' ∈ rowSpace ℂ (complementTriple d a b T)
        (graphTangentSpace (complementTriple d a b T)) N l j,
      (d - (complementTriple d a b T).output.rowLen l < j →
        ∀ i : Fin N, i.val = 0 → w' (.output, i) = u) ∧
      ∀ r (i i' : Fin N), i + i' + l + 1 = rectangleHeight a b r → w (r, i) + w' (r, i') = u := by
  obtain ⟨φ, hφ, hw⟩ := hw
  obtain ⟨I, hI⟩ := exists_isUnionArc hOne hφ.1
  have h₀ : T.output.rowLen 0 ≤ d := hd .output
  obtain ⟨ψ, J, hJ, hψ, hψu, hsum⟩ := hI.exists_residual (a := a) (b := b) (hn .left) (hn .right)
    (hn .output) hd hla hlb hj hjd hφ.2 u fun h ↦ by
      rw [← hu h ⟨0, by omega⟩ rfl]
      refine hw (.output, ⟨0, by omega⟩) ?_
      change T.output.rowLen 0 - T.output.rowLen (0 + l) < j
      rw [zero_add]
      omega
  let S := complementTriple d a b T
  let w' (p : Role × Fin N) : ℂ :=
    if (S.diagram p.1).rowLen p.2 - (S.diagram p.1).rowLen (p.2 + l) < j then
      rowReading ℂ (S.diagram p.1) j l (ψ p.1) p.2
    else if h : p.2 + l < rectangleHeight a b p.1 then
      u - w (p.1, ⟨rectangleHeight a b p.1 - l - 1 - p.2, by
        have : rectangleHeight a b p.1 ≤ a + b := by
          cases p.1 <;> dsimp only [rectangleHeight] <;> omega
        omega⟩)
    else 0
  refine ⟨w', ⟨ψ, ⟨hJ.mem_graphTangentSpace, hψ⟩, fun p hp ↦ ite_eq_left hp⟩, fun h i hi ↦ ?_,
    fun r i i' hii ↦ ?_⟩
  · rw [hψu h]
    have h₁ : S.output.rowLen 0 ≤ d := rowLen_complementTriple_le T .output 0
    change d - S.output.rowLen l < j at h
    refine (ite_eq_left ?_).trans (by rw [hi]; rfl)
    change S.output.rowLen i - S.output.rowLen (i + l) < j
    rw [hi, zero_add]
    omega
  · have h₁ : (S.diagram r).rowLen i' = _ := rowLen_complementTriple T r (by omega)
    have h₂ : (S.diagram r).rowLen (i' + l) = _ := rowLen_complementTriple T r (by omega)
    rw [show rectangleHeight a b r - 1 - i' = i + l by omega] at h₁
    rw [show rectangleHeight a b r - 1 - (i' + l) = i by omega] at h₂
    have h₃ := (T.diagram r).rowLen_anti 0 i (Nat.zero_le _)
    have h₄ := (T.diagram r).rowLen_anti i (i + l) (Nat.le_add_right _ _)
    have h₅ := hd r
    have hi : rectangleHeight a b r - l - 1 - i = i' := by omega
    have hi' : rectangleHeight a b r - l - 1 - i' = i := by omega
    by_cases h : (T.diagram r).rowLen i - (T.diagram r).rowLen (i + l) < j
    · have h₆ : w' (r, i') = _ := ite_eq_left (by dsimp only; omega)
      rw [hw (r, i) h, h₆]
      have h₇ := hsum r i (by omega) h
      rwa [hi] at h₇
    · have h₆ : w' (r, i') = u - w (r, i) := by
        refine (ite_eq_right (by dsimp only; omega)).trans
          ((dite_eq_left (by dsimp only; omega)).trans ?_)
        simp only [hi']
      rw [h₆, add_sub_cancel]

private theorem rowLen_eq {η : YoungDiagram} {d l i : ℕ} (hd : η.rowLen 0 ≤ d)
    (hlow : ∀ p : Fin d, l < η.colLen p) (hi : i ≤ l) : η.rowLen i = d := by
  refine le_antisymm ((η.rowLen_anti 0 i (Nat.zero_le _)).trans hd) ?_
  by_contra h
  have h₁ := YoungDiagram.mem_iff_lt_colLen.mpr (hlow ⟨d - 1, by omega⟩)
  have h₂ := YoungDiagram.mem_iff_lt_rowLen.mp h₁
  have h₃ := η.rowLen_anti i l hi
  dsimp only at h₂
  omega

private theorem rowLen_eq_zero {η : YoungDiagram} {i : ℕ} (hi : η.colLen 0 ≤ i) :
    η.rowLen i = 0 := by
  by_contra h
  exact ((rowLen_pos_iff_lt_height _ _).mp (Nat.pos_of_ne_zero h)).not_ge hi

/-- The values of a vector of a row space vanish at the empty rows. -/
private theorem apply_eq_zero {V : Submodule ℂ (DiagramTangentFamily ℂ U.diagram)} {l j N : ℕ}
    (hj : 1 ≤ j) {w : Role × Fin N → ℂ} (hw : w ∈ rowSpace ℂ U V N l j) {r : Role} {i : Fin N}
    (hi : (U.diagram r).rowLen i = 0) : w (r, i) = 0 := by
  obtain ⟨φ, -, hw⟩ := hw
  rw [hw (r, i) (by dsimp only; omega)]
  exact rowReading_of_not_eligible _ _ _ _ _ fun he ↦ by
    have : j ≤ (U.diagram r).rowLen i := he.1
    omega

/-- The row spaces consist of vectors whose first values agree and whose last values vanish. -/
theorem rowSpace_le_framedVectors (hOne : LR.coefficient U.left U.right U.output = 1)
    {d n l j N : ℕ} (hd : ∀ r, (U.diagram r).rowLen 0 ≤ d)
    (hlow : ∀ r (p : Fin d), l < (U.diagram r).colLen p)
    (hhigh : ∀ r (p : Fin d), (U.diagram r).colLen p + l < rectangleHeight n n r)
    (hj : 1 ≤ j) (hjd : j ≤ d) :
    rowSpace ℂ U (graphTangentSpace U) N l j ≤ framedVectors n l N := by
  intro w hw
  have hh (r) : (U.diagram r).colLen 0 + l < rectangleHeight n n r := hhigh r ⟨0, by omega⟩
  have hl (r) (i) (hi : i ≤ l) : (U.diagram r).rowLen i = d := rowLen_eq (hd r) (hlow r) hi
  refine ⟨?_, fun r i hi ↦ apply_eq_zero hj hw (rowLen_eq_zero (by have := hh r; omega))⟩
  obtain ⟨φ, hφ, hw⟩ := hw
  obtain ⟨I, hI⟩ := exists_isUnionArc hOne hφ.1
  have hln : l < n := (Nat.le_add_left _ _).trans_lt (hh .left)
  have hn (r) : (U.diagram r).colLen 0 ≤ rectangleHeight n n r := by have := hh r; omega
  obtain ⟨ψ, J, -, -, -, hsum⟩ := hI.exists_residual (a := n) (b := n) (hn .left) (hn .right)
    (hn .output) hd hln hln hj hjd hφ.2 _ fun _ ↦ rfl
  have key (r) : rowReading ℂ (U.diagram r) j l (φ r) 0 =
      rowReading ℂ U.output j l (φ .output) 0 := by
    have h₁ := hh r
    have h₂ := hsum r 0 (by omega) (by
      rw [hl r 0 (Nat.zero_le _), zero_add, hl r l le_rfl]
      omega)
    have h₃ := rowLen_complementTriple (d := d) (a := n) (b := n) U r
      (i := rectangleHeight n n r - l - 1 - 0) (by omega)
    rw [show rectangleHeight n n r - 1 - (rectangleHeight n n r - l - 1 - 0) = l by omega,
      hl r l le_rfl, Nat.sub_self] at h₃
    rwa [rowReading_of_not_eligible (φ := ψ r) _ _ _ _ fun he ↦
      absurd (h₃ ▸ he.1) (by omega), add_zero] at h₂
  have hw₀ (r) (i : Fin N) (hi : i.val = 0) :
      w (r, i) = rowReading ℂ U.output j l (φ .output) 0 := by
    rw [hw (r, i) (by dsimp only; rw [hi, hl r 0 (Nat.zero_le _), zero_add, hl r l le_rfl]; omega),
      ← key r]
    dsimp only
    rw [hi]
  exact fun i r r' hi ↦ (hw₀ r i hi).trans (hw₀ r' i hi).symm

private theorem reflectRows_apply (n l N : ℕ) (w : Role × Fin N → ℂ) (r : Role) (i : Fin N) :
    reflectRows n l N w (r, i) = if h : i + l < rectangleHeight n n r ∧ rectangleHeight n n r ≤ N
      then w (.output, ⟨0, by omega⟩) - w (r, ⟨rectangleHeight n n r - l - 1 - i, by omega⟩)
      else 0 := rfl

private theorem rectangleHeight_le (n : ℕ) (r : Role) : rectangleHeight n n r ≤ 2 * n := by
  cases r <;> dsimp only [rectangleHeight] <;> omega

private theorem lt_rectangleHeight {n l : ℕ} (hl : l + 1 < n) (r : Role) :
    l + 1 < rectangleHeight n n r := by
  cases r <;> dsimp only [rectangleHeight] <;> omega

/-- The value of the reflection at a row in terms of the value at the opposite row. -/
private theorem reflectRows_eq {n l N : ℕ} (hN : 2 * n ≤ N) (w : Role × Fin N → ℂ) {r : Role}
    {i i' i₀ : Fin N} (h : i + i' + l + 1 = rectangleHeight n n r) (h₀ : i₀.val = 0) :
    reflectRows n l N w (r, i) = w (.output, i₀) - w (r, i') := by
  rw [reflectRows_apply, dite_eq_left ⟨by omega, (rectangleHeight_le n r).trans hN⟩]
  congr 3 <;> exact Fin.ext (by dsimp only; omega)

private theorem reflectRows_eq_zero {n l N : ℕ} (w : Role × Fin N → ℂ) {r : Role} {i : Fin N}
    (h : rectangleHeight n n r ≤ i + l) : reflectRows n l N w (r, i) = 0 :=
  dite_eq_right fun h' ↦ h.not_gt h'.1

/-- The reflection preserves the framed vectors. -/
theorem reflectRows_mem {n l N : ℕ} (hN : 2 * n ≤ N) (hl : l + 1 < n) {w : Role × Fin N → ℂ}
    (hw : w ∈ framedVectors n l N) : reflectRows n l N w ∈ framedVectors n l N := by
  have h₀ (r) (i : Fin N) (hi : i.val = 0) : reflectRows n l N w (r, i) = w (.output, i) := by
    have h₁ := lt_rectangleHeight hl r
    have h₂ := rectangleHeight_le n r
    rw [reflectRows_eq hN w (i' := ⟨rectangleHeight n n r - l - 1, by omega⟩)
      (by dsimp only; omega) hi, hw.2 r _ (by dsimp only; omega), sub_zero]
  refine ⟨fun i r r' hi ↦ (h₀ r i hi).trans (h₀ r' i hi).symm, fun r i hi ↦ ?_⟩
  rcases hi.eq_or_lt with h | h
  · rw [reflectRows_eq hN w (i' := ⟨0, by omega⟩) (i₀ := ⟨0, by omega⟩)
      (by dsimp only; omega) rfl, hw.1 _ .output r rfl, sub_self]
  · exact reflectRows_eq_zero w (by omega)

/-- The reflection is an involution on the framed vectors. -/
theorem reflectRows_reflectRows {n l N : ℕ} (hN : 2 * n ≤ N) (hl : l + 1 < n)
    {w : Role × Fin N → ℂ} (hw : w ∈ framedVectors n l N) :
    reflectRows n l N (reflectRows n l N w) = w := by
  funext ⟨r, i⟩
  have h₁ := lt_rectangleHeight hl
  have h₂ := rectangleHeight_le n
  rcases lt_or_ge (i + l) (rectangleHeight n n r) with h | h
  · let i₀ : Fin N := ⟨0, by omega⟩
    have := h₁ .output
    have := h₂ .output
    have := h₂ r
    let i' : Fin N := ⟨rectangleHeight n n r - l - 1 - i, by omega⟩
    let m : Fin N := ⟨rectangleHeight n n .output - l - 1, by omega⟩
    have hi : i + i' + l + 1 = rectangleHeight n n r := by dsimp only [i']; omega
    have hi' : i' + i + l + 1 = rectangleHeight n n r := by omega
    have hm : i₀ + m + l + 1 = rectangleHeight n n .output := by dsimp only [i₀, m]; omega
    rw [reflectRows_eq hN _ hi (i₀ := i₀) rfl, reflectRows_eq hN w hm (i₀ := i₀) rfl,
      reflectRows_eq hN w hi' (i₀ := i₀) rfl, hw.2 .output m (by dsimp only [m]; omega)]
    ring
  · rw [reflectRows_eq_zero _ h, hw.2 r i (by omega)]

private theorem map_reflectRows_le (hOne : LR.coefficient U.left U.right U.output = 1)
    {d n l j N : ℕ} (hd : ∀ r, (U.diagram r).rowLen 0 ≤ d)
    (hlow : ∀ r (p : Fin d), l < (U.diagram r).colLen p)
    (hhigh : ∀ r (p : Fin d), (U.diagram r).colLen p + l < rectangleHeight n n r)
    (hN : 2 * n ≤ N) (hj : 1 ≤ j) (hjd : j ≤ d) :
    (rowSpace ℂ U (graphTangentSpace U) N l j).map (reflectRows n l N) ≤
      rowSpace ℂ (complementTriple d n n U)
        (graphTangentSpace (complementTriple d n n U)) N l j := by
  rintro _ ⟨w, hw, rfl⟩
  have hh (r) : (U.diagram r).colLen 0 + l < rectangleHeight n n r := hhigh r ⟨0, by omega⟩
  have hln : l < n := (Nat.le_add_left _ _).trans_lt (hh .left)
  let i₀ : Fin N := ⟨0, by omega⟩
  obtain ⟨w', hw', -, hsum⟩ := exists_mem_rowSpace_complementTriple (a := n) (b := n) hOne hd
    (fun r ↦ by have := hh r; omega) hln hln (by omega) hj hjd hw (w (.output, i₀))
    fun _ i hi ↦ congrArg (fun i ↦ w (.output, i)) (Fin.ext hi)
  convert hw' using 1
  funext ⟨r, i⟩
  have h₂ := rectangleHeight_le n r
  rcases lt_or_ge (i + l) (rectangleHeight n n r) with h | h
  · let i' : Fin N := ⟨rectangleHeight n n r - l - 1 - i, by omega⟩
    have h₁ : i + i' + l + 1 = rectangleHeight n n r := by dsimp only [i']; omega
    rw [reflectRows_eq hN w h₁ (i₀ := i₀) rfl, ← hsum r i' i (by omega), add_sub_cancel_left]
  · rw [reflectRows_eq_zero w h, apply_eq_zero hj hw']
    rcases lt_or_ge i.val (rectangleHeight n n r) with h' | h'
    · rw [rowLen_complementTriple U r h', rowLen_eq (hd r) (hlow r) (by omega), Nat.sub_self]
    · exact rowLen_complementTriple_eq_zero U r h'

/-- The reflection maps the row spaces of a triple onto those of the complement. -/
theorem map_reflectRows_rowSpace (hOne : LR.coefficient U.left U.right U.output = 1)
    {d n l j N : ℕ} (hd : ∀ r, (U.diagram r).rowLen 0 ≤ d)
    (hlow : ∀ r (p : Fin d), l < (U.diagram r).colLen p)
    (hhigh : ∀ r (p : Fin d), (U.diagram r).colLen p + l < rectangleHeight n n r)
    (hN : 2 * n ≤ N) (hj : 1 ≤ j) (hjd : j ≤ d) :
    (rowSpace ℂ U (graphTangentSpace U) N l j).map (reflectRows n l N) =
      rowSpace ℂ (complementTriple d n n U)
        (graphTangentSpace (complementTriple d n n U)) N l j := by
  refine le_antisymm (map_reflectRows_le hOne hd hlow hhigh hN hj hjd) fun w hw ↦ ?_
  have hn (r) : (U.diagram r).colLen 0 ≤ rectangleHeight n n r := by
    have : (U.diagram r).colLen 0 + l < _ := hhigh r ⟨0, by omega⟩
    omega
  have hl : l + 1 < n := by
    have h₁ : l < U.left.colLen 0 := hlow .left ⟨0, by omega⟩
    have h₂ : U.left.colLen 0 + l < n := hhigh .left ⟨0, by omega⟩
    omega
  have hcol (r) (p : Fin d) := colLen_complementTriple (a := n) (b := n) U r p.2
  have hOne' := (coefficient_complementTriple hn hd).trans hOne
  have hd' (r) := rowLen_complementTriple_le (d := d) (a := n) (b := n) U r 0
  have hlow' (r) (p : Fin d) : l < ((complementTriple d n n U).diagram r).colLen p := by
    have : (U.diagram r).colLen (d - 1 - p) + l < _ := hhigh r ⟨d - 1 - p, by omega⟩
    rw [hcol r p]
    omega
  have hhigh' (r) (p : Fin d) :
      ((complementTriple d n n U).diagram r).colLen p + l < rectangleHeight n n r := by
    have h₁ : l < (U.diagram r).colLen (d - 1 - p) := hlow r ⟨d - 1 - p, by omega⟩
    have h₂ : (U.diagram r).colLen (d - 1 - p) + l < _ := hhigh r ⟨d - 1 - p, by omega⟩
    rw [hcol r p]
    omega
  have h := map_reflectRows_le hOne' hd' hlow' hhigh' hN hj hjd
  rw [complementTriple_complementTriple hn hd] at h
  exact ⟨_, h ⟨w, hw, rfl⟩, reflectRows_reflectRows hN hl
    (rowSpace_le_framedVectors hOne' hd' hlow' hhigh' hj hjd hw)⟩

end RowSpaces

section Form

variable {n l N : ℕ}

/-- The values of a vector at the rows of a diagram, extended by zero. -/
private def rowValue (w : Role × Fin N → ℂ) (r : Role) (i : ℕ) : ℂ :=
  if h : i < N then w (r, ⟨i, h⟩) else 0

private theorem rowValue_val (w : Role × Fin N → ℂ) (r : Role) (i : Fin N) :
    rowValue w r i = w (r, i) := dite_eq_left i.2

private theorem rowValue_eq_zero {w : Role × Fin N → ℂ} (hw : w ∈ framedVectors n l N) {r : Role}
    {i : ℕ} (hi : rectangleHeight n n r ≤ i + l + 1) : rowValue w r i = 0 := by
  unfold rowValue
  split_ifs with h
  · exact hw.2 r _ hi
  · rfl

private theorem rowValue_zero {w : Role × Fin N → ℂ} (hw : w ∈ framedVectors n l N) (r : Role) :
    rowValue w r 0 = rowValue w .output 0 := by
  unfold rowValue
  split_ifs with h
  · exact hw.1 _ _ _ rfl
  · rfl

private theorem sum_eq_sum_range {m : ℕ} (hm : m ≤ N) {f : ℕ → ℂ} (hf : ∀ i, m ≤ i → f i = 0) :
    ∑ i : Fin N, f i = ∑ i ∈ range m, f i :=
  (Fin.sum_univ_eq_sum_range f N).trans (eventually_constant_sum hf hm)

private theorem sum_output (hN : 2 * n ≤ N) {v : Role × Fin N → ℂ} (hv : v ∈ framedVectors n l N)
    (w : Role × Fin N → ℂ) :
    ∑ i, v (.output, i) * (w (.output, i) - rowBefore w (.output, i)) =
      ∑ i ∈ range (rectangleHeight n n .output - l - 1),
        rowValue v .output i * (rowValue w .output i - rowValue w .output (i + 1)) := by
  rw [← sum_eq_sum_range (N := N) (by have := rectangleHeight_le n .output; omega) fun i hi ↦ by
    rw [rowValue_eq_zero hv (by omega), zero_mul]]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [rowValue_val, rowValue_val]
  rfl

private theorem sum_input (hN : 2 * n ≤ N) {v w : Role × Fin N → ℂ}
    (hv : v ∈ framedVectors n l N) (hw : w ∈ framedVectors n l N) {r : Role} (hr : r ≠ .output) :
    ∑ i, v (r, i) * (w (r, i) - rowBefore w (r, i)) =
      ∑ i ∈ range (rectangleHeight n n r - l - 1),
        rowValue v r (i + 1) * (rowValue w r (i + 1) - rowValue w r i) := by
  have h₀ : ∀ i, rectangleHeight n n r - l - 1 ≤ i →
      rowValue v r i * (rowValue w r i - rowValue w r (i - 1)) = 0 := fun i hi ↦ by
    rw [rowValue_eq_zero hv (by omega), zero_mul]
  have h₁ : ∑ i, v (r, i) * (w (r, i) - rowBefore w (r, i)) =
      ∑ i : Fin N, rowValue v r i * (rowValue w r i - rowValue w r (i - 1)) := by
    refine sum_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
    rw [rowValue_val v r ⟨i, hi⟩, rowValue_val w r ⟨i, hi⟩]
    congr 2
    have h₂ : rowBefore w (r, ⟨i, hi⟩) =
        if i = 0 then w (.output, ⟨i, hi⟩) else w (r, ⟨i - 1, by omega⟩) := by
      cases r <;> first | rfl | exact absurd rfl hr
    rw [h₂]
    split_ifs with h
    · subst h
      exact (hw.1 _ _ _ rfl).trans (rowValue_val w r ⟨0, hi⟩).symm
    · exact (rowValue_val w r ⟨i - 1, by omega⟩).symm
  rw [h₁, sum_eq_sum_range (by have := rectangleHeight_le n r; omega) h₀,
    ← eventually_constant_sum h₀ (Nat.le_succ _), sum_range_succ']
  simp

private theorem rowValue_reflectRows (hN : 2 * n ≤ N) (w : Role × Fin N → ℂ) (r : Role) {i i' : ℕ}
    (h : i + i' + l + 1 = rectangleHeight n n r) :
    rowValue (reflectRows n l N w) r i = rowValue w .output 0 - rowValue w r i' := by
  have := rectangleHeight_le n r
  rw [rowValue_val _ r ⟨i, by omega⟩, rowValue_val _ _ ⟨0, by omega⟩,
    rowValue_val _ r ⟨i', by omega⟩]
  exact reflectRows_eq hN w h rfl

/-- The reflection exchanges the two arguments of the form `E` on the framed vectors. -/
theorem rowForm_reflectRows {n l N : ℕ} (hN : 2 * n ≤ N) (hl : l + 1 < n)
    {v w : Role × Fin N → ℂ} (hv : v ∈ framedVectors n l N) (hw : w ∈ framedVectors n l N) :
    rowForm rowPosition ℂ (reflectRows n l N v) (reflectRows n l N w) =
      rowForm rowPosition ℂ w v := by
  rw [rowForm_rowPosition, rowForm_rowPosition, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ ↦ ?_
  have hv' := reflectRows_mem hN hl hv
  have hw' := reflectRows_mem hN hl hw
  have hvm := rowValue_eq_zero hv (r := r) (i := rectangleHeight n n r - l - 1) (by omega)
  have hv₀ := rowValue_zero hv r
  have hwm := rowValue_eq_zero hw (r := r) (i := rectangleHeight n n r - l - 1) (by omega)
  by_cases hr : r = .output
  · subst hr
    rw [sum_output hN hv', sum_output hN hw, ← sum_range_reflect, ← sub_eq_zero,
      ← sum_sub_distrib]
    set m := rectangleHeight n n .output - l - 1
    refine Eq.trans (sum_congr rfl fun i hi ↦ ?_) ((sum_range_sub (fun i ↦
      rowValue v .output i * rowValue w .output i - rowValue v .output 0 * rowValue w .output i)
        m).trans ?_)
    · have hi := mem_range.mp hi
      rw [rowValue_reflectRows hN v .output (i' := i + 1) (by omega),
        rowValue_reflectRows hN w .output (i' := i + 1) (by omega),
        rowValue_reflectRows hN w .output (i' := i) (by omega)]
      ring
    · rw [hvm, hwm]
      ring
  · rw [sum_input hN hv' hw' hr, sum_input hN hw hv hr, ← sum_range_reflect, ← sub_eq_zero,
      ← sum_sub_distrib]
    set m := rectangleHeight n n r - l - 1
    refine Eq.trans (sum_congr rfl fun i hi ↦ ?_) ((sum_range_sub (fun i ↦
      rowValue v r 0 * rowValue w r i - rowValue v r i * rowValue w r i) m).trans ?_)
    · have hi := mem_range.mp hi
      rw [rowValue_reflectRows hN v r (i' := i) (by omega),
        rowValue_reflectRows hN w r (i' := i) (by omega),
        rowValue_reflectRows hN w r (i' := i + 1) (by omega), ← hv₀]
      ring
    · rw [hvm, hwm]
      ring

end Form

end QtSelection.ContentRule
