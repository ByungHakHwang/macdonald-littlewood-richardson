import QtSelection.LR.Horn.Spectra.DeterminantPathDerivative
import QtSelection.LR.Horn.Spectra.SpectralFlagNormMinimum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# First derivative of weighted log Gram determinants

The derivative at zero is the weighted compressed trace. At a local
minimum it vanishes in every available direction.
-/

noncomputable section

open Matrix NormedSpace
open scoped Matrix Matrix.Norms.L2Operator

namespace QtSelection.LR.Horn

local instance (m : Type*) [Fintype m] [DecidableEq m] : NormedAlgebra ℝ (Matrix m m ℂ) :=
  NormedAlgebra.restrictScalars ℝ ℂ _

local instance (m : Type*) [Fintype m] [DecidableEq m] : NormedAlgebra ℚ (Matrix m m ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

/-- The first derivative of one log Gram determinant is the compressed trace. -/
theorem hasDerivAt_log_det_compression_exp_zero {m k : Type*}
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (U : Matrix m k ℂ) (hU : Uᴴ * U = 1) (H : Matrix m m ℂ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (Uᴴ * exp (t • H) * U).det.re)
      (Uᴴ * H * U).trace.re 0 := by
  let C (t : ℝ) := Uᴴ * exp (t • H) * U
  have hC₀ : C 0 = 1 := by simp [C, exp_zero, hU]
  have hExp : HasDerivAt (fun t : ℝ ↦ exp (t • H)) H 0 := by
    simpa only [zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul_const H (0 : ℝ)
  let L (i j : k) : Matrix m m ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M ↦ (Uᴴ * M * U) i j
      map_add' := fun M N ↦ by rw [Matrix.mul_add, Matrix.add_mul]; rfl
      map_smul' := fun d M ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have hEntries (i j : k) : HasDerivAt (fun t ↦ C t i j) ((Uᴴ * H * U) i j) 0 :=
    (L i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hExp
  have hDet : HasDerivAt (fun t ↦ (C t).det) (Uᴴ * H * U).trace 0 :=
    hasDerivAt_det_of_matrixPath_at_one hC₀ hEntries
  have hRe : HasDerivAt (fun t ↦ (C t).det.re) (Uᴴ * H * U).trace.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hDet
  have hOne : (C 0).det.re = 1 := by rw [hC₀, Matrix.det_one, Complex.one_re]
  have hn : (C 0).det.re ≠ 0 := by rw [hOne]; exact one_ne_zero
  change HasDerivAt (Real.log ∘ fun t ↦ (C t).det.re) _ 0
  simpa only [hOne, inv_one, one_mul] using (Real.hasDerivAt_log hn).comp 0 hRe

/-- The derivative of the weighted objective at the identity is the sum
of the weighted compressed traces. -/
theorem hasDerivAt_weightedFrameLogDet_zero {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    {k : ι → Type*} [∀ s, Fintype (k s)] [∀ s, DecidableEq (k s)]
    (U : ∀ s, Matrix m (k s) ℂ) (hU : ∀ s, (U s)ᴴ * U s = 1)
    (a : ι → ℝ) (H : Matrix m m ℂ) :
    HasDerivAt (weightedFrameLogDet U a H)
      (∑ s, a s * ((U s)ᴴ * H * U s).trace.re) 0 := by
  exact HasDerivAt.fun_sum fun s _ ↦
    (hasDerivAt_log_det_compression_exp_zero (U s) (hU s) H).const_mul (a s)

end QtSelection.LR.Horn
