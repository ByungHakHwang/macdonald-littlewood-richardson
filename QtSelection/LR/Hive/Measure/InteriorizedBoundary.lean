import QtSelection.LR.Hive.Measure.FaceDirection
import QtSelection.LR.Horn.Spectra.HiveScalarShift
import PartitionDivision.TauCeti.Combinatorics.Young.OfRowLens

/-!
# Full rows for translated hive boundaries

Adding full rows before the partitions translates the coordinates of
their positive exit rays. After transposition this is an affine shift
of the hive slopes, which preserves multiplicity one.
-/

noncomputable section

namespace QtSelection.LR.Hive.Measure

private theorem antitone_colLen_add (D : YoungDiagram) (M t : ℕ) :
    Antitone (fun i : Fin M ↦ D.colLen i.val+t) := fun _ _ h ↦
  Nat.add_le_add_right (D.colLen_anti _ _ h) _

/-- Adjoin `t` initial rows of length `M`; columns beyond `M` are removed. -/
def prependFullRows (M t : ℕ) (D : YoungDiagram) : YoungDiagram :=
  (YoungDiagram.ofRowLensFin (fun i : Fin M ↦ D.colLen i.val+t) (antitone_colLen_add D M t)).transpose

@[simp] theorem rowLen_transpose_prependFullRows (M t : ℕ) (D : YoungDiagram) (i : Fin M) :
    (prependFullRows M t D).transpose.rowLen i.val = D.transpose.rowLen i.val+t := by
  rw [prependFullRows,YoungDiagram.transpose_transpose,YoungDiagram.rowLen_ofRowLensFin,YoungDiagram.rowLen_transpose]

theorem height_transpose_prependFullRows_le (M t : ℕ) (D : YoungDiagram) :
    (prependFullRows M t D).transpose.colLen 0 ≤ M := by
  rw [prependFullRows,YoungDiagram.transpose_transpose]
  exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _

theorem colLen_prependFullRows (M t : ℕ) (D : YoungDiagram) (i : ℕ) :
    (prependFullRows M t D).colLen i = if i < M then D.colLen i+t else 0 := by
  by_cases hi : i < M
  · rw [ite_eq_left hi,← YoungDiagram.rowLen_transpose]
    simpa only [YoungDiagram.rowLen_transpose] using rowLen_transpose_prependFullRows M t D ⟨i,hi⟩
  · rw [ite_eq_right hi,prependFullRows,YoungDiagram.colLen_transpose]
    exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.le_of_not_gt hi)

/-- For a diagram fitting inside width `M`, all old rows are preserved
after the initial full rows. -/
theorem rowLen_prependFullRows (M t : ℕ) (D : YoungDiagram) (hD : D.rowLen 0 ≤ M) (r : ℕ) :
    (prependFullRows M t D).rowLen r = if r < t then M else D.rowLen (r-t) := by
  apply eq_of_forall_lt_iff
  intro c
  have hBound := (D.rowLen_anti 0 (r-t) (Nat.zero_le _)).trans hD
  rw [← YoungDiagram.mem_iff_lt_rowLen,YoungDiagram.mem_iff_lt_colLen,colLen_prependFullRows]
  by_cases hc : c < M
  · rw [ite_eq_left hc]
    by_cases hr : r < t
    · rw [ite_eq_left hr]
      omega
    · rw [ite_eq_right hr,← YoungDiagram.mem_iff_lt_rowLen,YoungDiagram.mem_iff_lt_colLen]
      omega
  · rw [ite_eq_right hc]
    split_ifs <;> omega

theorem height_prependFullRows_le (M t : ℕ) (D : YoungDiagram) :
    (prependFullRows M t D).colLen 0 ≤ D.colLen 0+t := by
  rw [colLen_prependFullRows]
  split_ifs <;> omega

private theorem scalarShift_cancel {n : ℕ} (h : Hive n ℝ) (a b : ℝ) :
    scalarShift (scalarShift h a b) (-a) (-b) = h := by
  apply Subtype.ext
  funext p
  change h.val p + (a*(p.val.2.val : ℝ) + b*(p.val.1.val : ℝ)) +
    ((-a)*(p.val.2.val : ℝ) + (-b)*(p.val.1.val : ℝ)) = h.val p
  ring

private theorem realBoundary_transpose_prependFullRows (M a b : ℕ) (lam mu nu : YoungDiagram) :
    realBoundary (shapeBoundary M (prependFullRows M a lam).transpose
      (prependFullRows M b mu).transpose (prependFullRows M (a+b) nu).transpose) =
      let old := realBoundary (shapeBoundary M lam.transpose mu.transpose nu.transpose)
      (fun i ↦ old.1 i+a,fun i ↦ old.2.1 i+b,fun i ↦ old.2.2 i+((a : ℝ)+b)) := by
  ext i
  · change (((prependFullRows M a lam).transpose.rowLen i.val : ℕ) : ℝ) =
      (lam.transpose.rowLen i.val : ℝ)+a
    rw [rowLen_transpose_prependFullRows,Nat.cast_add]
  · change (((prependFullRows M b mu).transpose.rowLen i.val : ℕ) : ℝ) =
      (mu.transpose.rowLen i.val : ℝ)+b
    rw [rowLen_transpose_prependFullRows,Nat.cast_add]
  · change (((prependFullRows M (a+b) nu).transpose.rowLen i.val : ℕ) : ℝ) =
      (nu.transpose.rowLen i.val : ℝ)+((a : ℝ)+b)
    rw [rowLen_transpose_prependFullRows,Nat.cast_add,Nat.cast_add]

/-- Prepending compatible numbers of full rows preserves LR
multiplicity one at any width accommodating the three diagrams. -/
theorem coefficient_prependFullRows_eq_one {M a b : ℕ} {lam mu nu : YoungDiagram}
    (hLam : lam.rowLen 0 ≤ M) (hMu : mu.rowLen 0 ≤ M) (hNu : nu.rowLen 0 ≤ M)
    (hOne : coefficient lam mu nu = 1) :
    coefficient (prependFullRows M a lam) (prependFullRows M b mu) (prependFullRows M (a+b) nu) = 1 := by
  rw [← coefficient_transpose]
  apply (coefficient_eq_one_iff_existsUnique_realHive (n := M)
    (height_transpose_prependFullRows_le M a lam) (height_transpose_prependFullRows_le M b mu)
    (height_transpose_prependFullRows_le M (a+b) nu)).mpr
  have hOne' : coefficient lam.transpose mu.transpose nu.transpose = 1 := by rwa [coefficient_transpose]
  have hLam' : lam.transpose.colLen 0 ≤ M := by simpa only [YoungDiagram.colLen_transpose] using hLam
  have hMu' : mu.transpose.colLen 0 ≤ M := by simpa only [YoungDiagram.colLen_transpose] using hMu
  have hNu' : nu.transpose.colLen 0 ≤ M := by simpa only [YoungDiagram.colLen_transpose] using hNu
  obtain ⟨g,hg,hUnique⟩ := (coefficient_eq_one_iff_existsUnique_realHive hLam' hMu' hNu').mp hOne'
  refine ⟨scalarShift g a b,?_,?_⟩
  · change boundary (scalarShift g a b) = _
    rw [boundary_scalarShift,hg,realBoundary_transpose_prependFullRows]
  · intro k hk
    let k₀ := scalarShift k (-(a : ℝ)) (-(b : ℝ))
    have hBack : boundary k₀ = realBoundary (shapeBoundary M lam.transpose mu.transpose nu.transpose) := by
      change boundary (scalarShift k (-(a : ℝ)) (-(b : ℝ))) = _
      rw [boundary_scalarShift,hk,realBoundary_transpose_prependFullRows]
      ext i <;> ring
    have hOld := hUnique k₀ hBack
    have hCancel : scalarShift k₀ a b = k := by
      simpa only [k₀,neg_neg] using scalarShift_cancel k (-(a : ℝ)) (-(b : ℝ))
    rw [← hCancel,hOld]

/-- The fixed translation uses one new full row for each input and
two for the output, all of width equal to the original output width. -/
theorem coefficient_interiorizedBoundary_eq_one {lam mu nu : YoungDiagram} (hOne : coefficient lam mu nu = 1) :
    let M := nu.rowLen 0
    coefficient (prependFullRows M 1 lam) (prependFullRows M 1 mu) (prependFullRows M 2 nu) = 1 := by
  have hPos : 0 < coefficient lam.transpose mu.transpose nu.transpose := by
    rw [coefficient_transpose,hOne]
    exact Nat.one_pos
  obtain ⟨hLam,hMu⟩ := input_height_le_output_of_coefficient_pos hPos
  rw [YoungDiagram.colLen_transpose,YoungDiagram.colLen_transpose] at hLam hMu
  exact coefficient_prependFullRows_eq_one (a := 1) (b := 1) hLam hMu le_rfl hOne

end QtSelection.LR.Hive.Measure
