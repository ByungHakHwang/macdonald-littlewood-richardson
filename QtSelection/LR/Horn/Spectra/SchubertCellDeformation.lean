import QtSelection.LR.Horn.Spectra.SchubertCellEquiv

/-!
# A deformation raising one pivot of a Schubert cell

Adding a nonzero coordinate at a later unoccupied row changes the last
nonzero position of one column. The resulting matrix has the desired
new flag position and specializes to the original normalized matrix.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n : ℕ}

/-- A normalized cell matrix with an extra entry in a chosen column. -/
def raiseSchubertPivotMatrix (S : Finset (Fin n)) (a : SchubertFreeEntry S → ℂ)
    (i : S) (j : Fin n) (t : ℂ) : Matrix (Fin n) S ℂ :=
  schubertCellMatrix S a + Matrix.single j i t

@[simp] theorem raiseSchubertPivotMatrix_zero (S : Finset (Fin n)) (a : SchubertFreeEntry S → ℂ)
    (i : S) (j : Fin n) : raiseSchubertPivotMatrix S a i j 0 = schubertCellMatrix S a := by
  simp [raiseSchubertPivotMatrix]

end QtSelection.LR.Horn
