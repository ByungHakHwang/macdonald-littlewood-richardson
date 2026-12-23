import QtSelection.LR.Horn.Spectra.AffineConstructibleClosure
import QtSelection.LR.Horn.Spectra.PluckerTensorInvariant

/-!
# A nonzero polynomial invariant of balanced Hermitian eigenflags

For integer spectral gaps, the Plücker tensor of a zero-sum Hermitian
family has a nonzero positive-degree homogeneous invariant for the
determinant-one action.
-/

noncomputable section

open Matrix
open scoped Matrix

namespace QtSelection.LR.Horn

/-- The polynomial invariant of a balanced Hermitian family with
integer spectral gaps, evaluated at its actual eigenflags. -/
theorem exists_homogeneous_spectralPluckerTensorInvariant {n : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (M : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hM : ∀ s, (M s).IsHermitian)
    (hZero : ∑ s, M s = 0) (N : ι × Fin n → ℕ)
    (hN : ∀ p, (N p : ℝ) = spectralGapWeight (hM p.1) p.2) :
    let r (p : ι × Fin n) := p.2.val + 1
    let v := pluckerTensorCoordinate (fun p ↦ spectralPrefixFrame (hM p.1) p.2) N
    ∃ d : ℕ, 0 < d ∧ ∃ q : MvPolynomial (PluckerTensorIndex (Fin (n + 1)) r N) ℂ,
      q.IsHomogeneous d ∧ MvPolynomial.eval v q ≠ 0 ∧
        ∀ (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ), G.det = 1 → ∀ x,
          MvPolynomial.eval (pluckerTensorMatrix r N G *ᵥ x) q = MvPolynomial.eval x q := by
  classical
  let r (p : ι × Fin n) := p.2.val + 1
  let v := pluckerTensorCoordinate (fun p ↦ spectralPrefixFrame (hM p.1) p.2) N
  let O := pluckerTensorOrbit r N v
  obtain ⟨S, hS, hPoints⟩ := exists_constructible_pluckerTensor_orbit r N v
  have hPreimage : (MvPolynomial.pointToPoint (k := ℂ) (K := ℂ)) ⁻¹' S = O :=
    Set.ext hPoints
  have hClosure : MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ O) = closure O := by
    rw [← hPreimage, zeroLocus_vanishingIdeal_eq_closure_of_constructible_closedPoints S hS]
  have hNoZero : 0 ∉ closure O :=
    zero_not_mem_closure_spectralPluckerTensor_orbit M hM hZero N hN
  apply exists_homogeneous_pluckerTensorInvariant_of_origin_notin_algebraicClosure r N v
  rw [hClosure]
  exact hNoZero

end QtSelection.LR.Horn
