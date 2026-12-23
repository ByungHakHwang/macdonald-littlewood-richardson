import QtSelection.FirstOrder.HookProducts
import QtSelection.FirstOrder.Phi

/-!
# First-order Macdonald computations

This module exposes diagonal evaluation, the first-order deformation identities,
the finite integer Schur-coordinate coefficients, and hook-length extraction.
-/

namespace QtSelection.FirstOrder

/-- If `f` is the hook product of `β` and its diagonal derivative is
`-weightSum (diagramPhiTable lam μ ν)`, then the entry of `diagramPhiTable lam μ ν` at `r`
is the sum of the exponents of `β` over the hooks of length `r`. -/
theorem diagramPhiTable_eq_hookLengthExponents
    (lam μ ν : YoungDiagram) (f : DiagonalLocal) (β : Hook →₀ ℤ)
    (hf : toParameterField f = hookProduct β)
    (hfirst : differentiate f = -weightSum (diagramPhiTable lam μ ν)) :
    diagramPhiTable lam μ ν = hookLengthExponents β := by
  ext r
  by_cases hr : r = 0
  · simp [hr]
  · rw [hookLengthExponents_apply]
    exact hookLengthExponents_of_structure_derivative f β _ hf hfirst r (Nat.pos_of_ne_zero hr)

end QtSelection.FirstOrder
