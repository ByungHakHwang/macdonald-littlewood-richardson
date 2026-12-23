import QtSelection.Factorization.SelectedHooks
import QtSelection.Geometry.Replication.Exponents
import QtSelection.Macdonald.Stability

/-!
# Hook exponents from an Euler identity

The Euler exponents of a tangent subspace lie between the hook multiplicities
of the two inputs, with a minus sign, and those of the output.
-/

noncomputable section

namespace QtSelection.DiagramTriple

open Geometry.Replication

variable (K : Type*) [Field K]
variable (T : DiagramTriple)

/-- The lower-sector Euler exponent lies between the two input hook
multiplicities with negative sign and the output hook multiplicity. -/
theorem eulerHookTable_bounds (V : Submodule K (DiagramTangentFamily K T.diagram))
    (a l : ℕ) :
    -(hookMultiplicity T.left a l : ℤ) - hookMultiplicity T.right a l ≤
        eulerHookTable K T.diagram V (a, l) ∧
      eulerHookTable K T.diagram V (a, l) ≤ hookMultiplicity T.output a l := by
  have h := lowerHookSectorRank_le K T.diagram V a l
  simp only [eulerHookTable_apply, eulerHookExponent, diagram_left, diagram_right,
    diagram_output] at h ⊢
  omega

/-- The Euler identity implies the P-coefficient formulation of the hook
product, including the exponent bounds and the classification of all
tagged selections. -/
theorem exists_bounded_hook_exponents_of_euler_identity
    (V : Submodule K (DiagramTangentFamily K T.diagram))
    (hEuler : Macdonald.stableStructureCoeff T.left T.right T.output =
      hookProduct (eulerHookTable K T.diagram V)) :
    ∃ β : Hook →₀ ℤ,
      (∀ a l : ℕ, -(hookMultiplicity T.left a l : ℤ) - hookMultiplicity T.right a l ≤
          β (a, l) ∧ β (a, l) ≤ hookMultiplicity T.output a l) ∧
      Macdonald.stableStructureCoeff T.left T.right T.output = hookProduct β ∧
      ∀ S : Finset (Role × (ℕ × ℕ)),
        (T.selectedCellProduct S = Macdonald.stableStructureCoeff T.left T.right T.output ↔
          ∀ a l : ℕ, (T.selectedHookCount S .output a l : ℤ) -
            T.selectedHookCount S .left a l - T.selectedHookCount S .right a l = β (a, l)) := by
  refine ⟨eulerHookTable K T.diagram V, T.eulerHookTable_bounds K V, hEuler, fun S ↦ ?_⟩
  rw [hEuler, T.selectedCellProduct_eq_hookProduct_iff]

end QtSelection.DiagramTriple
