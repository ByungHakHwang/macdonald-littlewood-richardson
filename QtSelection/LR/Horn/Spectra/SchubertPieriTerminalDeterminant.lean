import QtSelection.LR.Horn.Spectra.SchubertCoverPivotChart
import QtSelection.LR.Horn.Spectra.SchubertPieriPencil

/-!
# The determinant in a terminal Pieri chart

Only one pivot row moves in a terminal branch. Replacing that row by
a pencil covector leaves a determinant equal to the covector evaluated
on the corresponding normalized column.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

/-- Read the earlier pivots and a replacement covector at the moving
pivot. -/
def pieriTerminalPivotRead (b : Fin p → Fin n) (k : Fin p)
    (B : Matrix (Fin n) (Fin p) ℂ) (L : (Fin n → ℂ) →ₗ[ℂ] ℂ) :
    Matrix (Fin p) (Fin p) ℂ :=
  (B.submatrix b id).updateRow k (fun j ↦ L (B.col j))

/-- When the other pivot readings are normalized, the determinant only
reads the replacement covector on the moving column. -/
theorem det_pieriTerminalPivotRead (b t : Fin p → Fin n) (k : Fin p)
    (hChange : ∀ j, j ≠ k → b j = t j)
    (B : Matrix (Fin n) (Fin p) ℂ) (hB : B.submatrix t id = 1)
    (L : (Fin n → ℂ) →ₗ[ℂ] ℂ) :
    (pieriTerminalPivotRead b k B L).det = L (B.col k) := by
  let M : Matrix (Fin p) (Fin p) ℂ := 1
  let v (j : Fin p) := L (B.col j)
  have hM : pieriTerminalPivotRead b k B L = M.updateRow k v := by
    apply Matrix.ext
    intro i j
    by_cases hi : i = k
    · subst i
      simp [pieriTerminalPivotRead, v]
    · rw [pieriTerminalPivotRead, Matrix.updateRow_ne hi, Matrix.updateRow_ne hi]
      change B (b i) j = M i j
      rw [hChange i hi]
      exact congrFun (congrFun hB i) j
  have hSum : (∑ j, v j • M j) = v := by
    funext j
    simp [M, Matrix.one_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    (pieriTerminalPivotRead b k B L).det = (M.updateRow k (∑ j, v j • M j)).det := by rw [hM, hSum]
    _ = L (B.col k) := by rw [Matrix.det_updateRow_sum]; simp [M, v]

private theorem single_terminalPivot_preserves_normalization
    (b t : Fin p → Fin n) (hb : Function.Injective b) (k : Fin p)
    (hMove : b k < t k) (hChange : ∀ j, j ≠ k → b j = t j)
    (B : Matrix (Fin n) (Fin p) ℂ) (hB : B.submatrix t id = 1) (z : ℂ) :
    (B + Matrix.single (b k) k z).submatrix t id = 1 := by
  rw [← hB]
  apply Matrix.ext
  intro i j
  have hi : t i ≠ b k := by
    by_cases h : i = k
    · subst i
      exact hMove.ne.symm
    · rw [← hChange i h]
      exact fun he ↦ h (hb he)
  change B (t i) j + Matrix.single (b k) k z (t i) j = B (t i) j
  rw [Matrix.single_apply_of_row_ne hi.symm, add_zero]

/-- The earlier pivot minor is exactly the moving coordinate of a
normalized tail column. The earlier pivot precedes the new pivot, so
the original entry there is zero. -/
theorem det_submatrix_add_terminalPivot (b t : Fin p → Fin n) (hb : Function.Injective b) (k : Fin p)
    (hMove : b k < t k) (hChange : ∀ j, j ≠ k → b j = t j)
    (B : Matrix (Fin n) (Fin p) ℂ) (hB : B.submatrix t id = 1)
    (hSupport : ∀ i j, i < t j → B i j = 0) (z : ℂ) :
    ((B + Matrix.single (b k) k z).submatrix b id).det = z := by
  rw [det_submatrix_eq_entry_of_single_pivot_change b t k hChange _
    (single_terminalPivot_preserves_normalization b t hb k hMove hChange B hB z), Matrix.add_apply,
    hSupport _ _ hMove, Matrix.single_apply_same, zero_add]

/-- Replacing the earlier pivot row by a pencil covector gives an
affine equation with unit slope, even before taking the special
pencil parameter. -/
theorem det_pieriTerminalPencilPivotRead_add_single
    (b t : Fin p → Fin n) (hb : Function.Injective b) (k : Fin p)
    (hMove : b k < t k) (hChange : ∀ j, j ≠ k → b j = t j)
    (B : Matrix (Fin n) (Fin p) ℂ) (hB : B.submatrix t id = 1)
    (l : ℕ) (hl : (b k).val < l) (u z : ℂ) :
    (pieriTerminalPivotRead b k (B + Matrix.single (b k) k z)
      (pieriPencilCovector ℂ (b k).val l u 1)).det =
    pieriPencilCovector ℂ (b k).val l u 1 (B.col k) + z := by
  let L := pieriPencilCovector (n := n) ℂ (b k).val l u 1
  rw [det_pieriTerminalPivotRead b t k hChange _
    (single_terminalPivot_preserves_normalization b t hb k hMove hChange B hB z)]
  have hCol : (B + Matrix.single (b k) k z).col k = B.col k + z • Pi.single (b k) 1 := by
    funext i
    change B i k + Matrix.single (b k) k z i k = B i k + z * (Pi.single (b k) 1 : Fin n → ℂ) i
    by_cases hi : i = b k
    · subst i
      rw [Matrix.single_apply_same, Pi.single_eq_same, mul_one]
    · rw [Matrix.single_apply_of_row_ne (Ne.symm hi), Pi.single_eq_of_ne hi, mul_zero]
  change L ((B + Matrix.single (b k) k z).col k) = L (B.col k) + z
  rw [hCol, map_add, map_smul]
  change L (B.col k) + z * L (Pi.single (b k) 1) = L (B.col k) + z
  have hRead : L (Pi.single (b k) 1) = 1 := by
    simpa [L, hl] using pieriPencilCovector_single ℂ (b k).val l u 1 (b k)
  rw [hRead, mul_one]

/-- Analyticity of the affine pencil equation along an analytic family
of pivot columns. -/
theorem analyticAt_pieriTerminalPencilColumn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}
    (i l : ℕ) (u : E → ℂ) (B : E → Fin n → ℂ)
    (hu : AnalyticAt ℂ u x) (hB : ∀ k, AnalyticAt ℂ (fun y ↦ B y k) x) :
    AnalyticAt ℂ (fun y ↦ pieriPencilCovector ℂ i l (u y) 1 (B y)) x := by
  simp only [pieriPencilCovector_apply, one_pow, mul_one]
  apply Finset.analyticAt_fun_sum
  intro k _
  apply AnalyticAt.mul _ (hB k)
  by_cases hk : i ≤ k.val ∧ k.val < l
  · simp only [ite_eq_left hk]
    change AnalyticAt ℂ (u ^ (k.val-i)) x
    exact hu.pow _
  · simpa only [ite_eq_right hk] using (analyticAt_const (v := (0 : ℂ)) (x := x))

end QtSelection.LR.Horn
