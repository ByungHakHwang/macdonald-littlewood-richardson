import QtSelection.LR.Horn.Spectra.SpectralFlagSemiInvariant
import QtSelection.LR.Horn.Spectra.FlagPluckerCollapsedSpan

/-!
# The explicit flag polynomial of a Plücker invariant

The witness can be retained as a named polynomial so that its prefix
minor degrees remain available alongside its group characters.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

private abbrev Frame (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ
private abbrev PrefixLength (n : ℕ) (ι : Type*) : ι × Fin n → ℕ := fun p ↦ p.2.val+1

/-- The repeated prefix tensor of a single full frame for each flag. -/
def collapsedFlagPluckerPullback (N : ι × Fin n → ℕ)
    (q : MvPolynomial (PluckerTensorIndex (Fin (n+1)) (PrefixLength n ι) N) ℂ) :
    MvPolynomial (ι × Fin (n+1) × Fin (n+1)) ℂ :=
  MvPolynomial.rename (fun (p,i,j) ↦ (p.1,i,j))
    (flagPluckerPullback (fun p ↦ Nat.succ_le_succ p.2.isLt.le) N q)

omit [DecidableEq ι] in
private theorem flagFrameEval_collapsedFlagPluckerPullback (N : ι × Fin n → ℕ)
    (q : MvPolynomial (PluckerTensorIndex (Fin (n+1)) (PrefixLength n ι) N) ℂ) (F : ι → Frame n) :
    flagFrameEval F (collapsedFlagPluckerPullback N q) = flagFrameEval (fun p ↦ F p.1)
      (flagPluckerPullback (fun p ↦ Nat.succ_le_succ p.2.isLt.le) N q) := by
  exact MvPolynomial.eval_rename _ _ _

/-- The collapsed witness lies in the graded prefix-minor product space. -/
theorem collapsedFlagPluckerPullback_mem (N : ι × Fin n → ℕ)
    {q : MvPolynomial (PluckerTensorIndex (Fin (n+1)) (PrefixLength n ι) N) ℂ} {d : ℕ}
    (hq : q.IsHomogeneous d) : collapsedFlagPluckerPullback N q ∈
      flagPrefixMinorProductSpace (fun p ↦ Nat.succ_le_succ p.2.isLt.le) Prod.fst (d • N) :=
  rename_flagPluckerPullback_mem_flagPrefixMinorProductSpace _ Prod.fst hq

omit [DecidableEq ι] in
/-- A nonzero value of the Plücker invariant on the spectral tensor is
a nonzero value of the explicit frame witness on the sorted frames. -/
theorem flagFrameEval_collapsedFlagPluckerPullback_ne_zero (M : ι → Frame n)
    (hM : ∀ s, (M s).IsHermitian) (N : ι × Fin n → ℕ)
    (q : MvPolynomial (PluckerTensorIndex (Fin (n+1)) (PrefixLength n ι) N) ℂ)
    (hQ : MvPolynomial.eval (pluckerTensorCoordinate (fun p ↦ spectralPrefixFrame (hM p.1) p.2) N) q ≠ 0) :
    flagFrameEval (fun s ↦ spectralSortedFrame (hM s)) (collapsedFlagPluckerPullback N q) ≠ 0 := by
  rw [flagFrameEval_collapsedFlagPluckerPullback]
  have hEval := eval_flagPluckerPullback (fun p ↦ Nat.succ_le_succ p.2.isLt.le) N q
    (fun p ↦ spectralSortedFrame (hM p.1))
  simp only [flagPrefixTensor, flagPrefixFrame_spectralSortedFrame] at hEval
  exact fun hZero ↦ hQ (hEval.symm.trans hZero)

/-- The explicit polynomial witness has the stretched last-normalized
weights of its flags. -/
theorem flagSemiInvariant_collapsedFlagPluckerPullback (a : ι → Fin (n+1) → ℕ) (ha : ∀ s, Antitone (a s))
    {d : ℕ} :
    let r := PrefixLength n ι
    let N (p : ι × Fin n) := flagGapCount (a p.1) p.2
    ∀ (q : MvPolynomial (PluckerTensorIndex (Fin (n+1)) r N) ℂ), q.IsHomogeneous d →
      (∀ (G : Frame n), G.det = 1 → ∀ x,
        MvPolynomial.eval (pluckerTensorMatrix r N G *ᵥ x) q = MvPolynomial.eval x q) →
      FlagSemiInvariant (fun s i ↦ d * (a s i - a s (Fin.last n))) (collapsedFlagPluckerPullback N q) := by
  intro r N q hq hInv
  let h (p : ι × Fin n) : r p ≤ n+1 := Nat.succ_le_succ p.2.isLt.le
  constructor
  · intro G hG X
    rw [flagFrameEval_collapsedFlagPluckerPullback, flagFrameEval_collapsedFlagPluckerPullback]
    exact eval_flagPluckerPullback_mul_left h N q hInv (fun p ↦ X p.1) G hG
  · intro X U hU
    rw [flagFrameEval_collapsedFlagPluckerPullback, flagFrameEval_collapsedFlagPluckerPullback]
    have hRight := eval_flagPluckerPullback_mul_right h N q hq (fun p ↦ X p.1) (fun p ↦ U p.1) (fun p ↦ hU p.1)
    have hWeight : flagPrefixCharacter h N (fun p ↦ U p.1) =
        ∏ s, ∏ i : Fin (n+1), U s i i ^ (a s i - a s (Fin.last n)) := flagPrefixCharacter_eq_partition a ha U
    rw [hWeight] at hRight
    simpa only [← Finset.prod_pow, ← pow_mul, Nat.mul_comm d] using hRight

end QtSelection.LR.Horn
