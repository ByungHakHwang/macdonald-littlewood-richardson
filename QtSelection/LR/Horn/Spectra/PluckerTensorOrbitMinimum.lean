import QtSelection.LR.Horn.Spectra.PluckerTensorInvariant
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# A nonzero minimum of an invariant tensor orbit

A nonvanishing homogeneous invariant takes the same value at every
limit point of the orbit. Minimizing the squared coordinate norm on a
compact sublevel set gives a nonzero point minimal along the action.
-/

noncomputable section

open Matrix
open scoped Topology Matrix

namespace QtSelection.LR.Horn

private def coordSq {K : Type*} [Fintype K] (z : K → ℂ) : ℝ := ∑ x, ‖z x‖ ^ 2

private theorem continuous_coordSq {K : Type*} [Fintype K] :
    Continuous (coordSq (K := K)) :=
  continuous_finsetSum _ fun x _ ↦ (continuous_apply x).norm.pow 2

private theorem isCompact_coordSq_le {K : Type*} [Fintype K] (a : ℝ) :
    IsCompact {z : K → ℂ | coordSq z ≤ a} := by
  apply (isCompact_univ_pi
    (fun _ : K ↦ isCompact_closedBall (0 : ℂ) (max a 0 + 1))).of_isClosed_subset
    (isClosed_le continuous_coordSq continuous_const)
  intro z hz i _
  rw [Metric.mem_closedBall, dist_zero_right]
  have hi : ‖z i‖ ^ 2 ≤ a := (Finset.single_le_sum
    (f := fun x ↦ ‖z x‖ ^ 2) (fun x _ ↦ sq_nonneg ‖z x‖) (Finset.mem_univ i)).trans hz
  by_contra! h
  have hOne : 1 < ‖z i‖ := lt_of_le_of_lt (by linarith [le_max_right a 0]) h
  have ha : a < ‖z i‖ := lt_of_le_of_lt (by linarith [le_max_left a 0]) h
  nlinarith

variable {m ι : Type*} [Fintype m] [LinearOrder m] [Fintype ι] [DecidableEq ι]

/-- A homogeneous polynomial invariant nonzero at a tensor ensures a
nonzero norm minimizer on the Euclidean closure of its orbit. -/
theorem exists_nonzero_norm_minimizer_of_pluckerTensorInvariant
    (r N : ι → ℕ) (v : PluckerTensorIndex m r N → ℂ) {d : ℕ} (hd : 0 < d)
    (q : MvPolynomial (PluckerTensorIndex m r N) ℂ) (hq : q.IsHomogeneous d)
    (hv : MvPolynomial.eval v q ≠ 0)
    (hInv : ∀ (G : Matrix m m ℂ), G.det = 1 → ∀ x,
      MvPolynomial.eval (pluckerTensorMatrix r N G *ᵥ x) q = MvPolynomial.eval x q) :
    ∃ z ∈ closure (pluckerTensorOrbit r N v), MvPolynomial.eval z q = MvPolynomial.eval v q ∧
      z ≠ 0 ∧ ∀ (G : Matrix m m ℂ), G.det = 1 →
        (∑ x, ‖z x‖ ^ 2) ≤ ∑ x, ‖(pluckerTensorMatrix r N G *ᵥ z) x‖ ^ 2 := by
  let O := pluckerTensorOrbit r N v
  have hV : v ∈ O := ⟨1, Matrix.det_one, by rw [pluckerTensorMatrix_one, Matrix.one_mulVec]⟩
  let D : Set (PluckerTensorIndex m r N → ℂ) := {z | coordSq z ≤ coordSq v}
  have hK : IsCompact (D ∩ closure O) := (isCompact_coordSq_le _).inter_right isClosed_closure
  have hvD : v ∈ D := by change coordSq v ≤ coordSq v; exact le_rfl
  obtain ⟨z, hz, hMin⟩ := hK.exists_isMinOn ⟨v, hvD, subset_closure hV⟩ continuous_coordSq.continuousOn
  have hMinAll (w : PluckerTensorIndex m r N → ℂ) (hw : w ∈ closure O) : coordSq z ≤ coordSq w := by
    by_cases h : coordSq w ≤ coordSq v
    · exact hMin ⟨h, hw⟩
    · exact hz.1.trans (le_of_not_ge h)
  have hEval : MvPolynomial.eval z q = MvPolynomial.eval v q := by
    have hClosed : IsClosed {w | MvPolynomial.eval w q = MvPolynomial.eval v q} :=
      isClosed_eq (MvPolynomial.continuous_eval q) continuous_const
    apply closure_minimal ?_ hClosed hz.2
    rintro _ ⟨G, hG, rfl⟩
    exact hInv G hG v
  have hEval0 : MvPolynomial.eval 0 q = 0 := by
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
    by_contra h
    have he := hq h
    exact (Nat.ne_of_gt hd) (by simpa using he.symm)
  refine ⟨z, hz.2, hEval, fun he ↦ hv (hEval.symm.trans (he ▸ hEval0)), ?_⟩
  intro G hG
  apply hMinAll
  let g (w : PluckerTensorIndex m r N → ℂ) := pluckerTensorMatrix r N G *ᵥ w
  have hg : Continuous g := continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (continuous_apply j)
  have hMaps : Set.MapsTo g O O := by
    rintro _ ⟨H, hH, rfl⟩
    exact ⟨G * H, by rw [Matrix.det_mul, hG, hH, one_mul], by
      rw [pluckerTensorMatrix_mul]
      exact (Matrix.mulVec_mulVec v _ _).symm⟩
  exact hMaps.closure hg hz.2

end QtSelection.LR.Horn
