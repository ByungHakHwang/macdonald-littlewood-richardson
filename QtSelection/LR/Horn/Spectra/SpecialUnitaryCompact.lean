import QtSelection.LR.Horn.Spectra.SpectralFlagNormJensen
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Compactness of complex special unitary matrices

The unitary equations bound every entry by one, and the unitary and
determinant equations define a closed subset of that compact product.
-/

noncomputable section

open Matrix
open scoped Matrix

namespace QtSelection.LR.Horn

/-- Each entry of an isometric matrix has norm at most one. -/
theorem norm_matrix_entry_le_one_of_conjTranspose_mul {m k : Type*}
    [Fintype m] [DecidableEq m] [DecidableEq k] (U : Matrix m k ℂ)
    (hU : Uᴴ * U = 1) (i : m) (j : k) : ‖U i j‖ ≤ 1 := by
  have hCol : (∑ a, ‖U a j‖ ^ 2) = 1 := by
    simpa [diagonalCompression, Matrix.diagonal_one, hU] using
      (re_diagonalCompression_apply U (fun _ ↦ 1) j).symm
  have hBound : ‖U i j‖ ^ 2 ≤ 1 := by
    rw [← hCol]
    exact Finset.single_le_sum (fun a _ ↦ sq_nonneg ‖U a j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (U i j)]

end QtSelection.LR.Horn
