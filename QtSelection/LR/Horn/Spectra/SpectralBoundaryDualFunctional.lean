import QtSelection.LR.Horn.Spectra.DiagramFlagRepresentation
import QtSelection.LR.Horn.Spectra.FlagPairCoefficientFunctional
import QtSelection.LR.Horn.Spectra.FlagWeightDiagramSpan

/-!
# Highest coefficient functionals from integral spectra

The polynomial furnished by the realized boundary is the coefficient
of a nonzero functional on the tensor of the two stretched diagram
flags. Its lower unitriangular and diagonal relations hold on the
entire tensor representation.
-/

noncomputable section

open scoped Matrix TensorProduct

namespace QtSelection.LR.Horn

variable {n : ℕ}

private abbrev Frame (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ
private abbrev height_le (i : Fin (n+1)) : i.val+1 ≤ n+1 := Nat.succ_le_of_lt i.isLt
private abbrev rowGaps (D : YoungDiagram) (i : Fin (n+1)) : ℕ := D.rowLen i - D.rowLen (i.val+1)
private abbrev DiagramSpace (D : YoungDiagram) (n : ℕ) :=
  (cyclicPluckerFlagSpan (n := n+1) height_le (rowGaps D)).toSubmodule

/-- A realized integral boundary gives a nonzero dual coefficient in
the actual tensor of the appropriately stretched cyclic representations. -/
theorem exists_highestDiagramFlagDual_of_integral_hermitianSpectra (D E F : YoungDiagram)
    (hD : D.colLen 0 ≤ n+1) (hE : E.colLen 0 ≤ n+1)
    (hSp : HermitianSpectra (diagramSpectrum (n := n+1) D) (diagramSpectrum E) (diagramSpectrum F)) :
    ∃ (d : ℕ) (hd : 0 < d),
      let ρ := (diagramFlagRepresentation (stretch d D) (colLen_zero_stretch_le hd hD)).tprod
        (diagramFlagRepresentation (stretch d E) (colLen_zero_stretch_le hd hE))
      ∃ f : Module.Dual ℂ (DiagramSpace (stretch d D) n ⊗[ℂ] DiagramSpace (stretch d E) n), f ≠ 0 ∧
        (∀ (G : Frame n), G.IsLowerTriangular → (∀ i, G i i = 1) → ∀ z, f (ρ G z) = f z) ∧
        ∀ (x : Fin (n+1) → ℂ), (∀ i, x i ≠ 0) → ∀ z,
          f (ρ (Matrix.diagonal x) z) = (∏ i, x i ^ (stretch d F).rowLen i.val) * f z := by
  obtain ⟨d,hd,Q,hQ,hMem,hLower,hDiag⟩ :=
    exists_highestFlagMinorSlice_stretch_of_integral_hermitianSpectra D E F hD hE hSp
  let V : Fin 2 → Submodule ℂ (MvPolynomial (Fin (n+1) × Fin (n+1)) ℂ) := fun s ↦ Fin.cases
    (flagMinorSpan ℂ (colLen_zero_stretch_le hd hD))
    (fun _ ↦ flagMinorSpan ℂ (colLen_zero_stretch_le hd hE)) s
  have hV : Submodule.span ℂ (Set.range (singleFlagTensorPolynomial height_le (rowGaps (stretch d D)))) = V 0 :=
    span_singleFlagTensorPolynomial_rowGaps_eq_flagMinorSpan (colLen_zero_stretch_le hd hD) le_rfl
  have hW : Submodule.span ℂ (Set.range (singleFlagTensorPolynomial height_le (rowGaps (stretch d E)))) = V 1 :=
    span_singleFlagTensorPolynomial_rowGaps_eq_flagMinorSpan (colLen_zero_stretch_le hd hE) le_rfl
  obtain ⟨f,hf,hEval⟩ := exists_dualTensorFunction_of_flagFrameProductSpan height_le height_le V hV hW hQ hMem
  refine ⟨d,hd,f,hf,?_,?_⟩
  · intro G hG hDg z
    have h := dualTensorFunction_covariance_of_flagFrameEval height_le height_le Q f hEval G 1
      (by simpa only [one_mul] using hLower G hG hDg) z
    simpa only [Representation.tprod_apply, one_mul] using h
  · intro x hx z
    have h := dualTensorFunction_covariance_of_flagFrameEval height_le height_le Q f hEval
      (Matrix.diagonal x) (∏ i : Fin (n+1), x i ^ (d * F.rowLen i.val)) (hDiag x hx) z
    simpa only [Representation.tprod_apply, rowLen_stretch] using h

end QtSelection.LR.Horn
