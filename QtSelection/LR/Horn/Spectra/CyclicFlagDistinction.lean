import QtSelection.LR.Horn.Spectra.CyclicFlagSimpleRepresentation
import Mathlib.RepresentationTheory.Intertwining

/-!
# Distinguishing cyclic flags by their diagonal head characters

An equivalence identifies the least diagonal eigenspaces, hence their
characters under every diagonal matrix. Distinct weight lists give
nonisomorphic cyclic modules.
-/

noncomputable section

open scoped Matrix MonoidAlgebra

namespace QtSelection.LR.Horn

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {r : ι → ℕ}

/-- The head vector has the indicated diagonal character. -/
theorem standardCyclicFlagVector_diagonal (h : ∀ s, r s ≤ n) (N : ι → ℕ) (u : Fin n → ℂ) :
    (cyclicPluckerFlagSpan h N).toRepresentation (Matrix.diagonal u) (standardCyclicFlagVector h N) =
      flagTensorDiagonalWeight r N u (pluckerHeadCoordinate h N) • standardCyclicFlagVector h N := by
  apply Subtype.ext
  ext x
  change (pluckerTensorMatrix r N (Matrix.diagonal u) *ᵥ flagPrefixTensor h N (fun _ ↦ 1)) x =
    flagTensorDiagonalWeight r N u (pluckerHeadCoordinate h N) * flagPrefixTensor h N (fun _ ↦ 1) x
  rw [pluckerTensorMatrix_diagonal, Matrix.mulVec_diagonal, flagPrefixTensor_identity]
  by_cases hx : x = pluckerHeadCoordinate h N
  · rw [hx]
  · simp only [ite_eq_right hx, mul_zero]

end QtSelection.LR.Horn
