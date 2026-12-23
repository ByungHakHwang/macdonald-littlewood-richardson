import QtSelection.LR.Horn.Spectra.SchubertRowResidualPolynomial
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Differential of the polynomial row residual at a kernel line

At the central kernel, derivatives of the determinant and of the
elimination coefficients cancel. The remaining derivative evaluates
the perturbation on the kernel vector and eliminates the pivot rows.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {m d : ℕ}

/-- Compute the residual using a fixed candidate kernel vector with
last coordinate one. -/
theorem rowResidualColumn_eq_at_kernelVector {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (b : Fin m → R) (C : Matrix (Fin d) (Fin m) R)
    (v : Fin d → R) (u : Fin m → R) :
    rowResidualColumn A b C v =
      A.det • (C *ᵥ u + v) - (C * A.adjugate) *ᵥ (A *ᵥ u + b) := by
  rw [rowResidualColumn, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec u A.adjugate A,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add]
  abel

end QtSelection.LR.Horn
