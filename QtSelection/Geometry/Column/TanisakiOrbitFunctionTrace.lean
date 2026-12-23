import QtSelection.Geometry.Column.TanisakiOrbitEvaluation
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Trace

/-!
# Trace on the function algebra of the finite orbit

Pulling back functions by a relabelling acts by a permutation matrix in the
delta basis. Its trace counts the fixed assignments.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas

variable (K : Type u) [Field K] (μ : YoungDiagram) {H : ℕ}

private abbrev orbitAssignments (μ : YoungDiagram) (H : ℕ) := TanisakiOrbit.{u} μ H

local notation "O" => orbitAssignments μ H

/-- Relabel the functions on the orbit by pulling back along inverse relabelling. -/
def tanisakiOrbitFunctionsRelabel (σ : Equiv.Perm (OrderedLabel.{u} μ.card)) :
    Module.End K (O → K) where
  toFun f a := f (tanisakiOrbitRelabel μ σ.symm a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem tanisakiOrbitFunctionsRelabel_apply (σ : Equiv.Perm (OrderedLabel.{u} μ.card))
    (f : O → K) (a : O) :
    tanisakiOrbitFunctionsRelabel K μ σ f a = f (tanisakiOrbitRelabel μ σ.symm a) :=
  rfl

/-- An assignment is fixed exactly when it is constant along the permutation. -/
theorem tanisakiOrbitRelabel_symm_fixed_iff (σ : Equiv.Perm (OrderedLabel.{u} μ.card)) (a : O) :
    tanisakiOrbitRelabel μ σ.symm a = a ↔ ∀ i, a.val (σ i) = a.val i := by
  constructor
  · intro h i
    exact congrArg (fun b : O ↦ b.val i) h
  · intro h
    exact Subtype.ext (funext h)

/-- The trace of the pullback action is the number of fixed labelled assignments. -/
theorem trace_tanisakiOrbitFunctionsRelabel (σ : Equiv.Perm (OrderedLabel.{u} μ.card)) :
    LinearMap.trace K (O → K) (tanisakiOrbitFunctionsRelabel K μ σ) =
      (Fintype.card (Function.fixedPoints (tanisakiOrbitRelabel μ (H := H) σ.symm)) : K) := by
  classical
  let τ : Equiv.Perm O := tanisakiOrbitRelabel μ σ.symm
  have h : LinearMap.toMatrix (Pi.basisFun K O) (Pi.basisFun K O)
      (tanisakiOrbitFunctionsRelabel K μ σ) = τ.permMatrix K := by
    ext a b
    simp [PEquiv.toMatrix_apply, τ, Pi.single_apply]
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K O), h, Matrix.trace_permutation,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

end QtSelection.Geometry.Column
