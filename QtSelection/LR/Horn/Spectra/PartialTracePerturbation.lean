import QtSelection.LR.Horn.Spectra.SpectralContinuity

/-!
# Ordered partial traces under a quadratic approximation
-/

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator Topology
open Asymptotics Filter

namespace QtSelection.LR.Horn

variable {n : ℕ}

/-- Operator-norm errors of smaller order pass to every ordered partial trace. -/
theorem partialSpectrum_sub_isLittleO {A B : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ t, (A t).IsHermitian) (hB : ∀ t, (B t).IsHermitian)
    (K : Finset (Fin n)) {g : ℝ → ℝ}
    (hErr : (fun t ↦ A t - B t) =o[𝓝 0] g) :
    (fun t ↦ (∑ i ∈ K, sortedSpectrum (hA t) i) - ∑ i ∈ K, sortedSpectrum (hB t) i)
      =o[𝓝 0] g := by
  have hEach (i : Fin n) :
      (fun t ↦ sortedSpectrum (hA t) i - sortedSpectrum (hB t) i) =o[𝓝 0] g := by
    apply IsLittleO.of_bound
    intro c hc
    filter_upwards [hErr.bound hc] with t ht
    exact (by
      rw [Real.norm_eq_abs]
      exact abs_sortedSpectrum_sub_le_opNorm (hA t) (hB t) i :
        ‖sortedSpectrum (hA t) i - sortedSpectrum (hB t) i‖ ≤ ‖A t - B t‖).trans ht
  simp only [← Finset.sum_sub_distrib]
  exact IsLittleO.fun_sum fun i _ ↦ hEach i

/-- A nonzero quadratic coefficient determines the side of an ordered
partial-trace wall when a Hermitian approximation has smaller error. -/
theorem eventually_partialSpectrum_sign_of_quadratic
    {A B : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ t, (A t).IsHermitian) (hB : ∀ t, (B t).IsHermitian)
    (K : Finset (Fin n)) {c q : ℝ} (hq : q ≠ 0)
    (hErr : (fun t ↦ A t-B t) =o[𝓝 0] (fun t : ℝ ↦ t^2))
    (hApprox : ∀ᶠ t in 𝓝 0, (∑ i ∈ K, sortedSpectrum (hB t) i) = c+t^2*q) :
    ∀ᶠ t in 𝓝[>] 0, 0 < q*((∑ i ∈ K, sortedSpectrum (hA t) i)-c) := by
  have hErr' := (partialSpectrum_sub_isLittleO hA hB K hErr).bound
    (by positivity : 0 < |q|/2)
  filter_upwards [hErr'.filter_mono nhdsWithin_le_nhds,
    hApprox.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hbt ht₀
  have ht' : 0 < t := ht₀
  have htSq : 0 < t^2 := sq_pos_of_pos ht'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos htSq, hbt] at ht
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · apply mul_pos_of_neg_of_neg hneg
    rw [abs_of_neg hneg] at ht
    have hx := (abs_le.mp ht).2
    nlinarith only [hx, mul_neg_of_pos_of_neg htSq hneg]
  · apply mul_pos hpos
    rw [abs_of_pos hpos] at ht
    have hx := (abs_le.mp ht).1
    nlinarith only [hx, mul_pos htSq hpos]

/-- Reindexing preserves the order of a matrix-valued remainder. -/
theorem matrix_reindex_isLittleO {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    {F : ℝ → Matrix ι ι ℂ} {g : ℝ → ℝ} {l : Filter ℝ} (h : F =o[l] g) :
    (fun t ↦ Matrix.reindex e e (F t)) =o[l] g := by
  let L := (Matrix.reindexLinearEquiv ℝ ℂ e e).toContinuousLinearEquiv.toContinuousLinearMap
  have hBound : (fun t ↦ Matrix.reindex e e (F t)) =O[l] F :=
    IsBigO.of_bound ‖L‖ (Eventually.of_forall fun t ↦ L.le_opNorm (F t))
  exact hBound.trans_isLittleO h

end QtSelection.LR.Horn
