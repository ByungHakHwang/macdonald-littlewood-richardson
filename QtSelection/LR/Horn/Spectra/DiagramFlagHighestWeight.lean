import QtSelection.LR.Horn.Spectra.CyclicFlagDistinction
import QtSelection.LR.Horn.Spectra.CyclicFlagHighestFunctional
import QtSelection.LR.Horn.Spectra.DiagonalDiagramWeight
import QtSelection.LR.Horn.Spectra.DiagramFlagRepresentation
import QtSelection.LR.Horn.Spectra.FullFlagHeadCharacter

/-!
# Recognizing a diagram from a highest flag functional

The nonzero highest functional pairs nontrivially with the standard
cyclic flag. Its diagonal eigenrelations then recover the diagram's
row lengths.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n : ℕ}

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- The weight of a nonzero lower-unitriangular invariant functional
on the diagram flag representation determines that diagram. -/
theorem diagram_eq_of_flagRepresentation_dual_highest {μ ν : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) (hν : ν.colLen 0 ≤ n)
    (f : Module.Dual ℂ (diagramFlagSpace μ hμ)) (hf : f ≠ 0)
    (hLower : ∀ L : Mat n, L.IsLowerTriangular → (∀ i, L i i = 1) → ∀ v,
      f (diagramFlagRepresentation μ hμ L v) = f v)
    (hDiagonal : ∀ u : Fin n → ℂ, (∀ i, u i ≠ 0) → ∀ v,
      f (diagramFlagRepresentation μ hμ (Matrix.diagonal u) v) = (∏ i, u i ^ ν.rowLen i.val) * f v) :
    μ = ν := by
  let r (i : Fin n) := i.val+1
  let hr (i : Fin n) : r i ≤ n := Nat.succ_le_of_lt i.isLt
  let N (i : Fin n) := μ.rowLen i - μ.rowLen (i.val+1)
  let w : diagramFlagSpace μ hμ := standardCyclicFlagVector hr N
  have hW : f w ≠ 0 := by
    refine dualFunctional_apply_ne_zero_of_cyclic_triangular (diagramFlagRepresentation μ hμ)
      (hasHomogeneousMatrixCoefficients_diagramFlagRepresentation μ hμ) w (span_standardCyclicFlagVector hr N)
      (standardCyclicFlagVector_upperTriangular hr N) f hf hLower ?_
    exact fun u hu ↦ ⟨_,hDiagonal u hu⟩
  apply diagram_eq_of_diag_monomial_eq hμ hν
  intro u hu
  have hEig : diagramFlagRepresentation μ hμ (Matrix.diagonal u) w = (∏ i, u i ^ μ.rowLen i.val) • w :=
    (standardCyclicFlagVector_diagonal hr N u).trans
      (congrArg (fun a : ℂ ↦ a • w) (flagTensorHead_rowGapCount hμ u))
  have hEval := hDiagonal u hu w
  rw [hEig, map_smul, smul_eq_mul] at hEval
  exact mul_right_cancel₀ hW hEval

end QtSelection.LR.Horn
