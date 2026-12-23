import QtSelection.Macdonald.Duality.StructureCoefficients
import QtSelection.Macdonald.Norm.OmegaEvaluation

/-!
# The structure pairing of the integral Macdonald polynomials
-/

noncomputable section

namespace QtSelection.Macdonald

open YoungDiagram

variable {N d e : ℕ}

/-- The integral Macdonald polynomial in the lower-hook normalization. -/
def integralMacdonaldP (h : d ≤ N) (p : d.Partition) :
    TauCeti.symmetricHomogeneousSubmodule (Fin N) QTField d :=
  diagramLowerProduct (ofPartition p) • stableMacdonaldPBasis h p

/-- The integral pairing is the structure coefficient times the two input
lower-hook products and the output upper-hook product. -/
theorem genericPairing_multiply_integralMacdonaldP (h : d + e ≤ N)
    (p : d.Partition) (q : e.Partition) (r : (d + e).Partition) :
    KernelJet.genericPairing N (d + e)
      (multiplyHomogeneous N d e (integralMacdonaldP (by omega) p) (integralMacdonaldP (by omega) q))
      (integralMacdonaldP h r) =
      diagramLowerProduct (ofPartition p) * diagramLowerProduct (ofPartition q) *
        diagramUpperProduct (ofPartition r) *
          stableStructureCoeff (ofPartition p) (ofPartition q) (ofPartition r) := by
  simp only [integralMacdonaldP, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [genericPairing_multiply_stableMacdonaldPBasis h, stableMacdonaldNorm,
    stableMacdonaldPBasis_pairing_self_eq_hookNorm]
  field_simp [diagramLowerProduct_ne_zero]

end QtSelection.Macdonald
