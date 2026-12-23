import QtSelection.LR.Horn.Spectra.SpectralFlagSemiInvariant
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Extending a Borel character identity to all triangular matrices

Adding a scalar diagonal matrix avoids singularity outside a finite set.
The polynomial character identity on invertible triangular matrices
therefore extends by continuity.
-/

noncomputable section

open Matrix
open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Frame (n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ

/-- A polynomial right character identity on invertible upper triangular
matrices also holds when some diagonal entries vanish. -/
theorem flagSemiInvariant_of_invertible_upperTriangular
    {ι : Type*} [Fintype ι] {n : ℕ}
    (a : ι → Fin (n + 1) → ℕ) (P : MvPolynomial (ι × Fin (n + 1) × Fin (n + 1)) ℂ)
    (hLeft : ∀ (G : Frame n), G.det = 1 → ∀ F : ι → Frame n,
      flagFrameEval (fun s ↦ G * F s) P = flagFrameEval F P)
    (hRight : ∀ (F U : ι → Frame n), (∀ s, (U s).IsUpperTriangular) →
      (∀ s, (U s).det ≠ 0) →
      flagFrameEval (fun s ↦ F s * U s) P =
        (∏ s, ∏ i, U s i i ^ a s i) * flagFrameEval F P) :
    FlagSemiInvariant a P := by
  refine ⟨hLeft, fun F U hU ↦ ?_⟩
  let R (t : ℂ) (s : ι) := U s + t • (1 : Frame n)
  have hTri (t : ℂ) (s : ι) : (R t s).IsUpperTriangular := by
    intro i j hji
    have hji' : j < i := hji
    have hZero : U s i j = 0 := hU s hji
    change U s i j + t • (1 : Frame n) i j = 0
    rw [hZero, Matrix.one_apply_ne (ne_of_gt hji'), smul_zero, zero_add]
  let Bad := Set.range (fun p : ι × Fin (n + 1) ↦ -(U p.1 p.2 p.2))
  have hBad : Bad.Finite := Set.finite_range (fun p : ι × Fin (n + 1) ↦ -(U p.1 p.2 p.2))
  have hDense : Dense Badᶜ := by
    simpa only [Set.sdiff_eq, Set.univ_inter] using
      (dense_univ : Dense (Set.univ : Set ℂ)).sdiff_finite hBad
  have hDet (t : ℂ) (ht : t ∉ Bad) (s : ι) : (R t s).det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular (hTri t s)]
    refine Finset.prod_ne_zero_iff.mpr fun i _ hZero ↦ ?_
    apply ht
    refine ⟨(s, i), ?_⟩
    change U s i i + t • (1 : Frame n) i i = 0 at hZero
    rw [Matrix.one_apply_eq, smul_eq_mul, mul_one, add_comm] at hZero
    exact (eq_neg_of_add_eq_zero_left hZero).symm
  let L (t : ℂ) := flagFrameEval (fun s ↦ F s * R t s) P
  let C (t : ℂ) := (∏ s, ∏ i, R t s i i ^ a s i) * flagFrameEval F P
  have hRCont (s : ι) : Continuous fun t ↦ R t s := continuous_const.add (continuous_id.smul continuous_const)
  have hEntry (i j : Fin (n + 1)) : Continuous fun A : Frame n ↦ A i j :=
    (continuous_apply j).comp (continuous_apply i)
  have hL : Continuous L := (MvPolynomial.continuous_eval P).comp <| continuous_pi fun p ↦ by
    rcases p with ⟨s, i, j⟩
    exact (hEntry i j).comp (continuous_const.mul (hRCont s))
  have hC : Continuous C := by
    apply Continuous.mul_const
    exact continuous_finsetProd _ fun s _ ↦ continuous_finsetProd _ fun i _ ↦
      ((hEntry i i).comp (hRCont s)).pow _
  have hEq : Set.univ ⊆ {t : ℂ | L t = C t} := by
    rw [← hDense.closure_eq]
    apply closure_minimal _ (isClosed_eq hL hC)
    exact fun t ht ↦ hRight F (R t) (hTri t) (hDet t ht)
  have hAtZero : L 0 = C 0 := hEq (Set.mem_univ (0 : ℂ))
  simpa [L, C, R] using hAtZero

end QtSelection.LR.Horn
