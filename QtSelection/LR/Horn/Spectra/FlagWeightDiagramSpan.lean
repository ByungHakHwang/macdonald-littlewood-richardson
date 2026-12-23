import QtSelection.LR.Horn.Spectra.SpectralBoundaryMinorSpan
import QtSelection.Diagram

/-!
# Diagram shapes of the input minor spans

A bounded partition and its finite row-weight vector give the same
minor space. For the spectral witness the two weights are the row
lengths of the actual stretched input diagrams.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The weight and diagram descriptions of the minor product span agree
when the shapes fit in the ambient row range. -/
theorem flagWeightProductSpan_eq_flagFrameProductSpan_of_rowLen
    (a : ι → Fin (n+1) → ℕ) (ha : ∀ s, Antitone (a s))
    (μ : ι → YoungDiagram) (hμ : ∀ s, (μ s).colLen 0 ≤ n+1) (h : ∀ s i, a s i = (μ s).rowLen i) :
    flagWeightProductSpan a ha = flagFrameProductSpan (fun s ↦ flagMinorSpan ℂ (hμ s)) := by
  have hA : a = fun s (i : Fin (n+1)) ↦ (μ s).rowLen i := funext fun s ↦ funext (h s)
  subst a
  unfold flagWeightProductSpan
  congr 1
  funext s
  congr 1
  exact YoungDiagram.ofRowLensFin_rowLen (μ s) (hμ s)

variable {D E : YoungDiagram}

/-- Positive stretch preserves the bound on the number of rows. -/
theorem colLen_zero_stretch_le {d : ℕ} (hd : 0 < d) (hD : D.colLen 0 ≤ n+1) :
    (stretch d D).colLen 0 ≤ n+1 := by
  simpa using (colLen_stretch_block (j := 0) D hd).trans_le hD

/-- The minor product span of the two stretched inputs. -/
def stretchedFlagInputProductSpan (d : ℕ) (hd : 0 < d) (hD : D.colLen 0 ≤ n+1) (hE : E.colLen 0 ≤ n+1) :
    Submodule ℂ (MvPolynomial (Fin 2 × Fin (n+1) × Fin (n+1)) ℂ) :=
  flagFrameProductSpan (fun s ↦ Fin.cases
    (flagMinorSpan ℂ (colLen_zero_stretch_le hd hD))
    (fun _ ↦ flagMinorSpan ℂ (colLen_zero_stretch_le hd hE)) s)

/-- The highest weight polynomial furnished by a realized triple lies
in the minor product span for the actual stretched input partitions. -/
theorem exists_highestFlagMinorSlice_stretch_of_integral_hermitianSpectra (D E F : YoungDiagram)
    (hD : D.colLen 0 ≤ n+1) (hE : E.colLen 0 ≤ n+1)
    (hSp : HermitianSpectra (diagramSpectrum (n := n+1) D) (diagramSpectrum E) (diagramSpectrum F)) :
    ∃ (d : ℕ) (hd : 0 < d), ∃ Q : MvPolynomial (Fin 2 × Fin (n+1) × Fin (n+1)) ℂ,
      Q ≠ 0 ∧ Q ∈ stretchedFlagInputProductSpan d hd hD hE ∧
      (∀ (G : Matrix (Fin (n+1)) (Fin (n+1)) ℂ), G.IsLowerTriangular → (∀ i, G i i = 1) →
        ∀ X : Fin 2 → Matrix (Fin (n+1)) (Fin (n+1)) ℂ,
          flagFrameEval (fun s ↦ G*X s) Q = flagFrameEval X Q) ∧
      ∀ (x : Fin (n+1) → ℂ), (∀ i, x i ≠ 0) → ∀ X : Fin 2 → Matrix (Fin (n+1)) (Fin (n+1)) ℂ,
        flagFrameEval (fun s ↦ Matrix.diagonal x * X s) Q =
          (∏ i, x i ^ (d * F.rowLen i.val)) * flagFrameEval X Q := by
  obtain ⟨d,hd,Q,hQ,hMem,hLower,hDiag⟩ := exists_highestFlagMinorSlice_of_integral_hermitianSpectra D E F hSp
  refine ⟨d,hd,Q,hQ,?_,hLower,hDiag⟩
  let μ : Fin 2 → YoungDiagram := ![stretch d D, stretch d E]
  have hμ (s : Fin 2) : (μ s).colLen 0 ≤ n+1 := by
    fin_cases s
    · exact colLen_zero_stretch_le hd hD
    · exact colLen_zero_stretch_le hd hE
  have hA (s : Fin 2) (i : Fin (n+1)) :
      d * spectralBoundaryFlagWeight D E F s.castSucc i = (μ s).rowLen i := by
    fin_cases s
    · exact (rowLen_stretch d D i).symm
    · exact (rowLen_stretch d E i).symm
  have hProduct := flagWeightProductSpan_eq_flagFrameProductSpan_of_rowLen
    ((fun (s : Fin 3) (i : Fin (n+1)) ↦ d * spectralBoundaryFlagWeight D E F s i) ∘ Fin.castSucc)
    (fun s ↦ spectralBoundaryFlagWeight_stretch_antitone D E F d s.castSucc) μ hμ hA
  rw [hProduct] at hMem
  have hEq : (fun s ↦ flagMinorSpan ℂ (hμ s)) = (fun s ↦ Fin.cases
      (flagMinorSpan ℂ (colLen_zero_stretch_le hd hD))
      (fun _ ↦ flagMinorSpan ℂ (colLen_zero_stretch_le hd hE)) s) := by
    funext s
    fin_cases s <;> rfl
  simpa only [stretchedFlagInputProductSpan, ← hEq] using hMem

end QtSelection.LR.Horn
