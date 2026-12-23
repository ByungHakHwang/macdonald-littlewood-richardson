import QtSelection.LR.Horn.Spectra.SpectralFlagNormDerivative
import QtSelection.LR.Horn.Spectra.OrbitTangent

/-!
# The moment equation at a local norm minimum

Stationarity along every traceless Hermitian direction forces the
weighted frame projection sum to be scalar.
-/

noncomputable section

open Matrix
open scoped Matrix ComplexOrder

namespace QtSelection.LR.Horn

/-- An orthonormal frame family minimizing its log Gram objective in
every traceless Hermitian direction has a scalar weighted projection sum. -/
theorem exists_scalar_projectionSum_of_weightedFrameLogDet_localMin {n : ℕ}
    {ι : Type*} [Fintype ι] {k : ι → Type*} [∀ s, Fintype (k s)] [∀ s, DecidableEq (k s)]
    (U : ∀ s, Matrix (Fin n) (k s) ℂ) (hU : ∀ s, (U s)ᴴ * U s = 1) (a : ι → ℝ)
    (hMin : ∀ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian → H.trace = 0 →
      IsLocalMin (weightedFrameLogDet U a H) 0) :
    ∃ c : ℝ, (∑ s, (a s : ℂ) • (U s * (U s)ᴴ)) =
      (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  by_cases hn : n = 0
  · subst n
    exact ⟨0, Matrix.ext fun i _ ↦ Fin.elim0 i⟩
  let P : Matrix (Fin n) (Fin n) ℂ := ∑ s, (a s : ℂ) • (U s * (U s)ᴴ)
  have hScalar (d : ℝ) : IsSelfAdjoint (d : ℂ) := Complex.conj_ofReal d
  have hP : P.IsHermitian := by
    change (∑ s, (a s : ℂ) • (U s * (U s)ᴴ))ᴴ = _
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun s _ ↦
      (Matrix.isHermitian_mul_conjTranspose_self (U s)).smul (hScalar (a s))
  let c := P.trace.re / n
  let C : Matrix (Fin n) (Fin n) ℂ := (c : ℂ) • 1
  let H := P - C
  have hC : C.IsHermitian := Matrix.isHermitian_one.smul (hScalar c)
  have hH : H.IsHermitian := hP.sub hC
  have hc : c * (n : ℝ) = P.trace.re := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn)
  have hCTrace : C.trace = (P.trace.re : ℂ) := by
    change ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).trace = _
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    exact_mod_cast hc
  have hHTrace : H.trace = 0 := by
    change (P - C).trace = 0
    rw [Matrix.trace_sub, hCTrace, trace_eq_ofReal_re_of_isHermitian hP, sub_self]
  have hDeriv := (hMin H hH hHTrace).deriv_eq_zero
  rw [(hasDerivAt_weightedFrameLogDet_zero U hU a H).deriv] at hDeriv
  have hWeighted :
      (∑ s, a s * ((U s)ᴴ * H * U s).trace.re) = (H * P).trace.re := by
    have hComplex :
        (∑ s, (a s : ℂ) • ((U s)ᴴ * H * U s).trace) = (H * P).trace := by
      change _ = (H * ∑ s, (a s : ℂ) • (U s * (U s)ᴴ)).trace
      rw [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
    simpa only [Complex.re_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using congrArg Complex.re hComplex
  rw [hWeighted] at hDeriv
  have hHP : H * P = Hᴴ * H + (c : ℂ) • H := by
    have hPC : P = H + C := (sub_add_cancel P C).symm
    calc
      H * P = H * (H + C) := congrArg (H * ·) hPC
      _ = _ := by
        rw [Matrix.mul_add, hH.eq]
        change _ + H * ((c : ℂ) • 1) = _
        rw [Matrix.mul_smul, mul_one]
  rw [hHP, Matrix.trace_add, Matrix.trace_smul, hHTrace, smul_zero, add_zero] at hDeriv
  have hSquareTrace := trace_eq_ofReal_re_of_isHermitian (Matrix.isHermitian_conjTranspose_mul_self H)
  rw [hDeriv, Complex.ofReal_zero] at hSquareTrace
  have hH₀ : H = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hSquareTrace.symm
  exact ⟨c, sub_eq_zero.mp hH₀⟩

end QtSelection.LR.Horn
