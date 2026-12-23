import QtSelection.LR.Horn.Spectra.CyclicFlagSchurCharacter
import QtSelection.LR.Horn.Spectra.CyclicFlagSimpleRepresentation
import QtSelection.LR.Horn.Spectra.CyclicFlagPolynomialAction
import QtSelection.LR.Horn.Spectra.FlagRowGapDegree

/-!
# Cyclic flag representations indexed by Young diagrams

For a diagram of height at most `n`, use its row gaps as multiplicities
of the corresponding standard prefixes. This supplies the simple
representation, dimension, and character on the same module.
-/

noncomputable section

open scoped Matrix MonoidAlgebra InnerProductSpace
open TauCeti

namespace QtSelection.LR.Horn

variable {n : ℕ}

private abbrev diagramFlagSubrepresentation (μ : YoungDiagram) (_h : μ.colLen 0 ≤ n) :=
  cyclicPluckerFlagSpan (r := fun i : Fin n ↦ i.val+1)
    (fun i ↦ Nat.succ_le_of_lt i.isLt) (fun i ↦ μ.rowLen i - μ.rowLen (i.val+1))

/-- The cyclic span attached to the columns of a bounded diagram. -/
abbrev diagramFlagSpace (μ : YoungDiagram) (h : μ.colLen 0 ≤ n) :=
  (diagramFlagSubrepresentation μ h).toSubmodule

/-- The simple cyclic flag action indexed by a diagram's column heights. -/
abbrev diagramFlagRepresentation (μ : YoungDiagram) (h : μ.colLen 0 ≤ n) :
    Representation ℂ (Matrix (Fin n) (Fin n) ℂ) (diagramFlagSpace μ h) :=
  (diagramFlagSubrepresentation μ h).toRepresentation

theorem isSimpleModule_diagramFlagRepresentation (μ : YoungDiagram) (h : μ.colLen 0 ≤ n) :
    IsSimpleModule ℂ[Matrix (Fin n) (Fin n) ℂ] (diagramFlagRepresentation μ h).asModule :=
  isSimpleModule_cyclicPluckerFlagSpan _ _

theorem diagramFlagRepresentation_adjoint (μ : YoungDiagram) (h : μ.colLen 0 ≤ n)
    (G : Matrix (Fin n) (Fin n) ℂ) (x y) :
    ⟪x,diagramFlagRepresentation μ h G y⟫_ℂ = ⟪diagramFlagRepresentation μ h Gᴴ x,y⟫_ℂ :=
  pluckerTensorRepresentation_adjoint _ _ G x.val y.val

theorem hasHomogeneousMatrixCoefficients_diagramFlagRepresentation (μ : YoungDiagram) (h : μ.colLen 0 ≤ n) :
    HasHomogeneousMatrixCoefficients (diagramFlagRepresentation μ h) μ.card := by
  rw [← sum_rowGap_mul_height_eq_card h]
  exact hasHomogeneousMatrixCoefficients_cyclicPluckerFlagSpan _ _

theorem finrank_diagramFlagRepresentation (μ : YoungDiagram) (h : μ.colLen 0 ≤ n) :
    Module.finrank ℂ (diagramFlagRepresentation μ h).asModule = Module.finrank ℂ (flagMinorSpan ℂ h) := by
  rw [(diagramFlagRepresentation μ h).asModuleEquiv.finrank_eq]
  exact finrank_cyclicPluckerFlagSpan_eq_flagMinorSpan _ _ h
    (span_singleFlagTensorPolynomial_rowGaps_eq_flagMinorSpan h le_rfl)

theorem trace_diagramFlagRepresentation_diagonal (μ : YoungDiagram) (h : μ.colLen 0 ≤ n) (x : Fin n → ℂ) :
    LinearMap.trace ℂ _ (diagramFlagRepresentation μ h (Matrix.diagonal x)) =
      MvPolynomial.eval x (diagramSchurPoly n ℂ μ) :=
  trace_cyclicPluckerFlagSpan_diagonal _ _ h
    (span_singleFlagTensorPolynomial_rowGaps_eq_flagMinorSpan h le_rfl) x

end QtSelection.LR.Horn
