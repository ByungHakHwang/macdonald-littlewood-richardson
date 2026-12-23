import QtSelection.LR.Horn.Spectra.DiagramFlagTensorMultiplicity
import QtSelection.LR.Horn.Spectra.MatrixPolynomialSimpleClassification
import QtSelection.LR.Horn.Spectra.PolynomialTensorProducts

/-!
# Decomposition of the actual flag tensor

The flag tensor has homogeneous polynomial coefficients. Its matrix
action is semisimple by Cauchy, and its Schur character gives the
multiplicity of each simple summand.
-/

noncomputable section

open scoped Matrix MonoidAlgebra
open TauCeti QtSelection.LR

namespace QtSelection.LR.Horn

/-- The flag tensor has an actual decomposition with the LR
multiplicities in every rank. -/
theorem exists_diagramFlag_tensor_decomposition {n : ℕ} {A B : YoungDiagram}
    (hA : A.colLen 0 ≤ n) (hB : B.colLen 0 ≤ n) :
    ∃ (r : ℕ) (label : Fin r → BoundedFlagShape n (A.card + B.card)),
      Nonempty ((Π₀ i, (boundedFlagRepresentation (label i)).asModule) ≃ₗ[ℂ[Matrix (Fin n) (Fin n) ℂ]]
        ((diagramFlagRepresentation A hA).tprod (diagramFlagRepresentation B hB)).asModule) ∧
      ∀ ν : BoundedFlagShape n (A.card + B.card),
        coefficient A B (YoungDiagram.ofPartition ν.val) = Nat.card {i : Fin r // label i = ν} := by
  let ρA := diagramFlagRepresentation A hA
  let ρB := diagramFlagRepresentation B hB
  let ρ := ρA.tprod ρB
  have hPoly : HasHomogeneousMatrixCoefficients ρ (A.card+B.card) :=
    HasHomogeneousMatrixCoefficients.tprod (ρ := ρA) (σ := ρB)
      (hasHomogeneousMatrixCoefficients_diagramFlagRepresentation A hA)
      (hasHomogeneousMatrixCoefficients_diagramFlagRepresentation B hB)
  have hSemi : Representation.IsSemisimpleRepresentation ρ := isSemisimpleRepresentation_of_homogeneous ρ hPoly
  exact exists_diagramFlag_tensor_decomposition_of_classification hA hB hSemi
    (fun S hS ↦ exists_diagramFlag_moduleEquiv_of_simple_homogeneous ρ hPoly S hS)

end QtSelection.LR.Horn
