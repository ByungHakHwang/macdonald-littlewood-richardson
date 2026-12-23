import QtSelection.LR.Hive.Measure.CoordinateDilation

/-!
# Exit multiplicities after reflection

A unit boundary edge of the original triangle contributes one dual ray.
Rows of equal length give the same coordinate after reflection, so the
density there is the number of such rows. The count is a gap between
consecutive row lengths of the conjugated diagram.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

/-- Count the rows of a given length, including the padded rows of length zero. -/
def paddedRowMultiplicity (n : ℕ) (p : YoungDiagram) (k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun i ↦ p.rowLen i.val = k).card

private def rowsLongerThan (n : ℕ) (p : YoungDiagram) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ k < p.rowLen i.val

private theorem card_rowsLongerThan {n : ℕ} (p : YoungDiagram)
    (hp : p.colLen 0 ≤ n) (k : ℕ) :
    (rowsLongerThan n p k).card = p.colLen k := by
  have he : rowsLongerThan n p k =
      (Finset.univ : Finset (Fin n)).filter (fun i ↦ i.val < p.colLen k) := by
    ext i
    simp only [rowsLongerThan, Finset.mem_filter, Finset.mem_univ, true_and]
    exact YoungDiagram.mem_iff_lt_rowLen.symm.trans YoungDiagram.mem_iff_lt_colLen
  rw [he, Fin.card_filter_val_lt, min_eq_right ((p.colLen_anti 0 k (Nat.zero_le _)).trans hp)]

/-- A support cap makes the count of zero rows equal to the padding length. -/
theorem paddedRowMultiplicity_zero {n : ℕ} (p : YoungDiagram) (hp : p.colLen 0 ≤ n) :
    paddedRowMultiplicity n p 0 = n - p.colLen 0 := by
  unfold paddedRowMultiplicity
  have he : (Finset.univ.filter fun i : Fin n ↦ p.rowLen i.val = 0) =
      Finset.univ \ rowsLongerThan n p 0 := by
    ext i
    simp only [rowsLongerThan, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [he, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, card_rowsLongerThan p hp]

/-- The multiplicity of a positive row length is the excess of its column
height over the next column height. -/
theorem paddedRowMultiplicity_succ {n : ℕ} (p : YoungDiagram) (hp : p.colLen 0 ≤ n) (k : ℕ) :
    paddedRowMultiplicity n p (k + 1) = p.colLen k - p.colLen (k + 1) := by
  unfold paddedRowMultiplicity
  have he : (Finset.univ.filter fun i : Fin n ↦ p.rowLen i.val = k + 1) =
      rowsLongerThan n p k \ rowsLongerThan n p (k + 1) := by
    ext i
    simp only [rowsLongerThan, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    omega
  have hsub : rowsLongerThan n p (k + 1) ⊆ rowsLongerThan n p k := by
    intro i hi
    simp only [rowsLongerThan, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  rw [he, Finset.card_sdiff_of_subset hsub, card_rowsLongerThan p hp, card_rowsLongerThan p hp]

/-- Positive row multiplicities are the gaps of the conjugated diagram. -/
theorem rowGap_transpose_eq_paddedRowMultiplicity {n : ℕ} (p : YoungDiagram)
    (hp : p.colLen 0 ≤ n) (k : ℕ) :
    rowGap p.transpose (k + 1) = (paddedRowMultiplicity n p (k + 1) : ℤ) := by
  rw [rowGap, Nat.add_sub_cancel, YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose,
    paddedRowMultiplicity_succ p hp]
  exact (Int.ofNat_sub (p.colLen_anti k (k + 1) (Nat.le_succ _))).symm

private theorem inputArray_eq_rowMultiplicity {n : ℕ} (p : YoungDiagram) (hp : p.colLen 0 ≤ n)
    (e : ℕ → ℝ) (hz : e 0 = (n : ℝ) - p.colLen 0)
    (hs : ∀ k, e (k + 1) = (rowGap p.transpose (k + 1) : ℝ)) :
    e = fun k ↦ (paddedRowMultiplicity n p k : ℝ) := by
  funext k
  cases k with
  | zero => rw [hz, paddedRowMultiplicity_zero p hp, Nat.cast_sub hp]
  | succ k => rw [hs, rowGap_transpose_eq_paddedRowMultiplicity p hp, Int.cast_natCast]

/-- The reflected exits agree with those of the conjugated boundary.
The reflection exchanges the two inputs. An unpadded output makes the
corner counts, including the normalized zero diagonal exit, agree. -/
theorem exits_of_conjugate_boundary_eq_paddedRowMultiplicities
    {n m : ℕ} {lam mu nu : YoungDiagram} {g : Vertex m → ℝ}
    (hN : nu.colLen 0 = n) (hnL : lam.colLen 0 ≤ n) (hnR : mu.colLen 0 ≤ n)
    (hmL : lam.rowLen 0 ≤ m) (hmR : mu.rowLen 0 ≤ m) (hmO : nu.rowLen 0 ≤ m)
    (hg : boundaryMap g = realBoundary (shapeBoundary m mu.transpose lam.transpose nu.transpose)) :
    (LatticeDensities.fromLabels g).exits =
      (fun k ↦ (paddedRowMultiplicity n mu k : ℝ),
        fun k ↦ (paddedRowMultiplicity n lam k : ℝ),
        fun k ↦ (paddedRowMultiplicity n nu k : ℝ)) := by
  have hL : mu.transpose.colLen 0 ≤ m := by simpa using hmR
  have hR : lam.transpose.colLen 0 ≤ m := by simpa using hmL
  have hO : nu.transpose.colLen 0 ≤ m := by simpa using hmO
  change (leftRay g, rightRay g, diagonalRay g) = _
  apply Prod.ext
  · apply inputArray_eq_rowMultiplicity mu hnR
    · simp [leftRay, leftPart_succ_eq_rowLen hg hL 0, outputPart_succ_eq_rowLen hg hO 0, hN]
    · intro k
      simp [leftRay, leftPart_succ_eq_rowLen hg hL, rowGap]
  · apply Prod.ext
    · apply inputArray_eq_rowMultiplicity lam hnL
      · simp [rightRay, rightPart_succ_eq_rowLen hg hR 0, outputPart_succ_eq_rowLen hg hO 0, hN]
      · intro k
        simp [rightRay, rightPart_succ_eq_rowLen hg hR, rowGap]
    · apply inputArray_eq_rowMultiplicity nu hN.le
      · simp [diagonalRay, hN]
      · intro k
        simp [diagonalRay, outputPart_succ_eq_rowLen hg hO, rowGap]

end QtSelection.LR.Hive.Measure.Inflation
