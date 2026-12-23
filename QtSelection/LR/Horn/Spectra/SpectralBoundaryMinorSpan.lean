import QtSelection.LR.Horn.Spectra.FlagThirdFrameMinorSpan
import QtSelection.LR.Horn.Spectra.FlagBoundaryHighestSlice
import QtSelection.LR.Horn.Spectra.SpectralFlagWitness

/-!
# A spectral witness in the flag minor product span

The invariant produced by a realized integral spectral boundary
belongs to the product of the three flag minor spaces. The same
witness can be specialized to the first two spaces while retaining
a nonzero value and the prescribed opposite weight on the left.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n : ℕ}

private abbrev Frame (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ
private abbrev FramePoly (ι : Type*) (n : ℕ) := MvPolynomial (ι × Fin (n+1) × Fin (n+1)) ℂ

/-- The stretched weights remain antitone. -/
theorem spectralBoundaryFlagWeight_stretch_antitone (D E F : YoungDiagram) (d : ℕ) (s : Fin 3) :
    Antitone (fun i : Fin (n+1) ↦ d * spectralBoundaryFlagWeight D E F s i) :=
  fun _ _ hij ↦ Nat.mul_le_mul_left _ (spectralBoundaryFlagWeight_antitone D E F s hij)

/-- A realized spectral boundary gives an actual flag-minor polynomial
witness of positive stretch, with the full right characters. -/
theorem exists_flagMinorSemiInvariant_of_integral_hermitianSpectra (D E F : YoungDiagram)
    (hSp : HermitianSpectra (diagramSpectrum (n := n+1) D) (diagramSpectrum E) (diagramSpectrum F)) :
    ∃ d : ℕ, 0 < d ∧ ∃ P : FramePoly (Fin 3) n,
      P ≠ 0 ∧ FlagSemiInvariant (fun s i ↦ d * spectralBoundaryFlagWeight D E F s i) P ∧
      P ∈ flagWeightProductSpan (fun s i ↦ d * spectralBoundaryFlagWeight D E F s i)
        (spectralBoundaryFlagWeight_stretch_antitone D E F d) := by
  obtain ⟨M,hM,hZero,hSpec⟩ := exists_balanced_spectralBoundaryFlags D E F hSp
  let a := spectralBoundaryFlagWeight (n := n+1) D E F
  have ha : ∀ s, Antitone (a s) := spectralBoundaryFlagWeight_antitone D E F
  let N (p : Fin 3 × Fin n) := flagGapCount (a p.1) p.2
  have hN (p : Fin 3 × Fin n) : (N p : ℝ) = spectralGapWeight (hM p.1) p.2 := by
    have hle : a p.1 p.2.succ ≤ a p.1 p.2.castSucc := ha p.1 (Nat.le_succ _)
    change ((a p.1 p.2.castSucc - a p.1 p.2.succ : ℕ) : ℝ) = _
    rw [Nat.cast_sub hle, spectralGapWeight, hSpec, hSpec]
    ring
  obtain ⟨d,hd,q,hq,hEv,hInv⟩ := exists_homogeneous_spectralPluckerTensorInvariant M hM hZero N hN
  let P := collapsedFlagPluckerPullback N q
  let w (s : Fin 3) (i : Fin (n+1)) := d * a s i
  let b (s : Fin 3) := w s (Fin.last n)
  have hP := flagFrameEval_collapsedFlagPluckerPullback_ne_zero M hM N q hEv
  have hSemi := flagSemiInvariant_collapsedFlagPluckerPullback a ha q hq hInv
  have hFull : (fun s i ↦ d * (a s i - a s (Fin.last n)) + b s) = w := by
    funext s i
    rw [show b s = d * a s (Fin.last n) from rfl, ← Nat.mul_add, Nat.sub_add_cancel (ha s (Fin.le_last i))]
  let Q := flagDeterminantTwist b P
  have hQ := flagFrameEval_flagDeterminantTwist_ne_zero b P (fun s ↦ spectralSortedFrame (hM s))
    (fun s ↦ det_spectralSortedFrame_ne_zero (hM s)) hP
  have hQ₀ : Q ≠ 0 := by
    intro h
    apply hQ
    change MvPolynomial.eval _ Q = 0
    rw [h, map_zero]
  have hQchar : FlagSemiInvariant w Q := hFull ▸ hSemi.determinantTwist b
  refine ⟨d,hd,Q,hQ₀,hQchar,?_⟩
  apply flagDeterminantTwist_mem_flagWeightProductSpan
  have hWeight : (d • N) = fun p : Fin 3 × Fin n ↦ flagGapCount (w p.1) p.2 := by
    funext p
    simp [w, N, flagGapCount, Nat.mul_sub_left_distrib, Pi.smul_apply]
  simpa only [hWeight] using collapsedFlagPluckerPullback_mem N hq

private theorem totalBoundaryWeight (D E F : YoungDiagram)
    (hSp : HermitianSpectra (diagramSpectrum (n := n+1) D) (diagramSpectrum E) (diagramSpectrum F)) (d : ℕ) :
    (∑ s : Fin 3, ∑ i : Fin (n+1), d * spectralBoundaryFlagWeight D E F s i) =
      (n+1)*(d * F.rowLen 0) := by
  simp_rw [← Finset.mul_sum]
  rw [sum_spectralBoundaryFlagWeight D E F (hermitianSpectra_trace hSp)]
  ring

/-- At a fixed invertible third frame the witness remains nonzero
and lies in the prescribed product of the two input minor spaces. -/
theorem exists_flagMinorSlice_of_integral_hermitianSpectra (D E F : YoungDiagram)
    (hSp : HermitianSpectra (diagramSpectrum (n := n+1) D) (diagramSpectrum E) (diagramSpectrum F))
    (J : Frame n) (hJ : J.det ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ ∃ P : FramePoly (Fin 3) n,
      FlagSemiInvariant (fun s i ↦ d * spectralBoundaryFlagWeight D E F s i) P ∧
      flagThirdFrameSlice J P ≠ 0 ∧
      flagThirdFrameSlice J P ∈ flagWeightProductSpan
        ((fun s i ↦ d * spectralBoundaryFlagWeight D E F s i) ∘ Fin.castSucc)
        (fun s ↦ spectralBoundaryFlagWeight_stretch_antitone D E F d s.castSucc) := by
  obtain ⟨d,hd,P,hP,hSemi,hMem⟩ := exists_flagMinorSemiInvariant_of_integral_hermitianSpectra D E F hSp
  refine ⟨d,hd,P,hSemi,?_,flagThirdFrameSlice_mem_flagWeightProductSpan J _ _ hMem⟩
  exact flagThirdFrameSlice_ne_zero hP hSemi (totalBoundaryWeight D E F hSp d) J hJ

/-- The highest weight slice provided by a spectral triple belongs to
the product of the actual flag minor spaces at the stretched input weights. -/
theorem exists_highestFlagMinorSlice_of_integral_hermitianSpectra (D E F : YoungDiagram)
    (hSp : HermitianSpectra (diagramSpectrum (n := n+1) D) (diagramSpectrum E) (diagramSpectrum F)) :
    ∃ d : ℕ, 0 < d ∧ ∃ Q : FramePoly (Fin 2) n,
      Q ≠ 0 ∧
      Q ∈ flagWeightProductSpan
        ((fun s i ↦ d * spectralBoundaryFlagWeight D E F s i) ∘ Fin.castSucc)
        (fun s ↦ spectralBoundaryFlagWeight_stretch_antitone D E F d s.castSucc) ∧
      (∀ (G : Frame n), G.IsLowerTriangular → (∀ i, G i i = 1) → ∀ X : Fin 2 → Frame n,
        flagFrameEval (fun s ↦ G*X s) Q = flagFrameEval X Q) ∧
      ∀ (x : Fin (n+1) → ℂ), (∀ i, x i ≠ 0) → ∀ X : Fin 2 → Frame n,
        flagFrameEval (fun s ↦ Matrix.diagonal x * X s) Q =
          (∏ i, x i ^ (d * F.rowLen i.val)) * flagFrameEval X Q := by
  obtain ⟨d,hd,P,hSemi,hQ,hMem⟩ := exists_flagMinorSlice_of_integral_hermitianSpectra D E F hSp
    (reversalFlagFrame n) (reversalFrame_det_ne_zero n)
  exact ⟨d,hd,flagThirdFrameSlice (reversalFlagFrame n) P,hQ,hMem,
    slice_eq_of_lowerUnitriangular hSemi (totalBoundaryWeight D E F hSp d),
    slice_diagonal_spectralBoundary hSemi (totalBoundaryWeight D E F hSp d)⟩

end QtSelection.LR.Horn
