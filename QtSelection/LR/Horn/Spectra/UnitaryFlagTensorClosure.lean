import QtSelection.LR.Horn.Spectra.UnitaryFlagTensor
import QtSelection.LR.Horn.Spectra.PluckerFrameMomentConverse
import QtSelection.LR.Horn.Spectra.SpecialUnitaryCompact
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Complete-flag representatives of orbit limits

Gram–Schmidt representatives remain complete flags under a limit. On
a bounded norm neighborhood the common scalar factor is also bounded,
so compactness gives a normalized flag at the limit.
-/

noncomputable section

open Matrix
open scoped Topology Matrix

namespace QtSelection.LR.Horn

private abbrev UGroup (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The compact topology on complete unitary frames. -/
theorem compactSpace_unitary_frame (n : ℕ) : CompactSpace (UGroup n) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary ?_
  intro U hU i j
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_matrix_entry_le_one_of_conjTranspose_mul U (Unitary.mem_iff.mp hU).1 i j

/-- A limit of the determinant-one orbit of a complete unitary flag tensor
is a scalar multiple of a compatible complete unitary flag tensor. -/
theorem exists_unitaryFlagTensor_smul_of_mem_orbit_closure
    (D : ι → UGroup (n + 1)) (N : ι × Fin n → ℕ)
    {z : PluckerTensorIndex (Fin (n + 1)) (fun p : ι × Fin n ↦ p.2.val + 1) N → ℂ}
    (hz : z ∈ closure (pluckerTensorOrbit (fun p : ι × Fin n ↦ p.2.val + 1) N (unitaryFlagTensor D N))) :
    ∃ c : ℂ, ∃ E : ι → UGroup (n + 1), z = c • unitaryFlagTensor E N := by
  let r (p : ι × Fin n) := p.2.val + 1
  let K := PluckerTensorIndex (Fin (n + 1)) r N
  let O := pluckerTensorOrbit r N (unitaryFlagTensor D N)
  let Q (w : K → ℂ) : ℝ := ∑ x, ‖w x‖ ^ 2
  let M := Q z + 1
  let V : Set (K → ℂ) := {w | Q w < M}
  have hQ : Continuous Q := continuous_finsetSum _ fun x _ ↦ (continuous_apply x).norm.pow 2
  have hV : IsOpen V := isOpen_lt hQ continuous_const
  have hZV : z ∈ V := by
    change Q z < Q z + 1
    exact lt_add_one _
  let _ : CompactSpace (UGroup (n + 1)) := compactSpace_unitary_frame _
  let C : Set (ℂ × (ι → UGroup (n + 1))) := Metric.closedBall 0 (Real.sqrt M) ×ˢ Set.univ
  let φ (x : ℂ × (ι → UGroup (n + 1))) : K → ℂ := x.1 • unitaryFlagTensor x.2 N
  have hφ : Continuous φ := continuous_fst.smul ((continuous_unitaryFlagTensor N).comp continuous_snd)
  have hCC : IsCompact C := (isCompact_closedBall _ _).prod isCompact_univ
  have hClosure : IsClosed (φ '' C) := (hCC.image hφ).isClosed
  have hScale (c : ℂ) (E : ι → UGroup (n + 1)) : Q (c • unitaryFlagTensor E N) = ‖c‖ ^ 2 := by
    change (∑ x, ‖(c • unitaryFlagTensor E N) x‖ ^ 2) = _
    simp only [Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum, unitaryFlagTensor_normSq, mul_one]
  have hSubset : O ∩ V ⊆ φ '' C := by
    rintro w ⟨⟨G, _, hG⟩, hNear⟩
    obtain ⟨c, E, hF⟩ := exists_unitaryFlagTensor_smul_of_mulVec D N G
    have he : w = c • unitaryFlagTensor E N := hG.symm.trans hF
    have hb : ‖c‖ ^ 2 ≤ M := by
      change Q w < M at hNear
      rw [he, hScale] at hNear
      exact hNear.le
    refine ⟨(c, E), ⟨?_, Set.mem_univ _⟩, he.symm⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Real.le_sqrt_of_sq_le hb
  obtain ⟨⟨c, E⟩, _, h⟩ := closure_minimal hSubset hClosure (hV.closure_inter ⟨hz, hZV⟩)
  exact ⟨c, E, h.symm⟩

/-- A nonvanishing homogeneous invariant at a complete flag tensor gives
a family of complete orthonormal flags whose weighted projectors sum to
a scalar. -/
theorem exists_balanced_unitaryFlags_of_tensorInvariant
    (D : ι → UGroup (n + 1)) (N : ι × Fin n → ℕ) {d : ℕ} (hd : 0 < d)
    (q : MvPolynomial (PluckerTensorIndex (Fin (n + 1)) (fun p : ι × Fin n ↦ p.2.val + 1) N) ℂ)
    (hq : q.IsHomogeneous d) (hNonzero : MvPolynomial.eval (unitaryFlagTensor D N) q ≠ 0)
    (hInv : ∀ (G : Square (n + 1)), G.det = 1 → ∀ x,
      MvPolynomial.eval (pluckerTensorMatrix (fun p : ι × Fin n ↦ p.2.val + 1) N G *ᵥ x) q =
        MvPolynomial.eval x q) :
    ∃ (E : ι → UGroup (n + 1)) (a : ℝ),
      (∑ p, (↑(N p : ℝ) : ℂ) • (unitaryFlagPrefix E p * (unitaryFlagPrefix E p)ᴴ)) =
        (a : ℂ) • (1 : Square (n + 1)) := by
  obtain ⟨z, hz, _, hz₀, hMin⟩ := exists_nonzero_norm_minimizer_of_pluckerTensorInvariant
    (fun p : ι × Fin n ↦ p.2.val + 1) N (unitaryFlagTensor D N) hd q hq hNonzero hInv
  obtain ⟨c, E, hE⟩ := exists_unitaryFlagTensor_smul_of_mem_orbit_closure D N hz
  have hc : c ≠ 0 := by
    intro hc
    apply hz₀
    rw [hE, hc, zero_smul]
  rw [hE] at hMin
  obtain ⟨a, ha⟩ := exists_scalar_projectionSum_of_pluckerTensor_minimum
    (fun p : ι × Fin n ↦ p.2.val + 1) N (unitaryFlagPrefix E)
    (unitaryFlagPrefix_conjTranspose_mul E) c hc hMin
  exact ⟨E, a, ha⟩

end QtSelection.LR.Horn
