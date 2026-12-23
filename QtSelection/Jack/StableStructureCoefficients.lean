import QtSelection.Jack.MacdonaldBasis
import QtSelection.Jack.StructureCoefficients
import QtSelection.Macdonald.StructureDerivative.BasisJet

/-!
# Stable Jack structure coefficients

The actual monic Jack basis is the residue of the regular Macdonald family
along `q = 1 + α u`, `t = 1 + u`. In the stable range, the local product
coefficients are independent of the finite alphabet, because their images
are the stable Macdonald coefficients under an injective field embedding.
-/

noncomputable section

namespace QtSelection.Jack

open MvPolynomial PartitionDivision.Macdonald
open _root_.QtSelection.Macdonald (partitionVectorOfDiagram youngDiagram_partitionVectorOfDiagram
  requiredVariables stableStructureCoeff structureCoeff_ofDiagram_eq_stable
  card_youngDiagram_eq_partitionVectorDegree structureCoeff_eq_zero_of_degree_ne structureCoeff)

variable {N : ℕ}

/-- The actual regular Macdonald family in the stable homogeneous degrees. -/
def macdonaldDeformedFamily (N : ℕ) : StableFamily N (LocalRing JackField) :=
  fun lam h ↦ deformedP h ⟨lam, rfl⟩

theorem isLexUnitriangular_macdonaldDeformedFamily (lam : Nat.PartitionVector N)
    (h : partitionVectorDegree lam ≤ N) :
    IsLexUnitriangular (macdonaldDeformedFamily N lam h) lam :=
  isLexUnitriangular_deformedP h ⟨lam, rfl⟩

@[simp]
theorem map_macdonaldDeformedFamily_toRatFunc (lam : Nat.PartitionVector N)
    (h : partitionVectorDegree lam ≤ N) :
    MvPolynomial.map toRatFunc (macdonaldDeformedFamily N lam h) =
      MvPolynomial.map jackFieldMap (macdonaldP lam) :=
  map_deformedP_toRatFunc h ⟨lam, rfl⟩

@[simp]
theorem map_macdonaldDeformedFamily_residue (lam : Nat.PartitionVector N)
    (h : partitionVectorDegree lam ≤ N) :
    MvPolynomial.map residue (macdonaldDeformedFamily N lam h) = jackP h ⟨lam, rfl⟩ :=
  map_deformedP_residue h ⟨lam, rfl⟩

/-- The product coefficient of the actual local basis. -/
def localStructureCoeff (lam mu nu : Nat.PartitionVector N) : LocalRing JackField :=
  deformedStructureCoeff (macdonaldDeformedFamily N) isLexUnitriangular_macdonaldDeformedFamily
    lam mu nu

/-- The product coefficient of the actual Jack basis in the stable range. -/
def jackStructureCoeff (lam mu nu : Nat.PartitionVector N) : JackField :=
  specializedStructureCoeff (macdonaldDeformedFamily N) isLexUnitriangular_macdonaldDeformedFamily
    lam mu nu

theorem residue_localStructureCoeff (lam mu nu : Nat.PartitionVector N) :
    residue (localStructureCoeff lam mu nu) = jackStructureCoeff lam mu nu :=
  residue_deformedStructureCoeff _ _ lam mu nu

theorem toRatFunc_localStructureCoeff (lam mu nu : Nat.PartitionVector N)
    (h : partitionVectorDegree lam + partitionVectorDegree mu ≤ N) :
    toRatFunc (localStructureCoeff lam mu nu) = jackFieldMap (structureCoeff lam mu nu) :=
  toRatFunc_deformedStructureCoeff _ _ map_macdonaldDeformedFamily_toRatFunc lam mu nu h

private theorem degree_partitionVectorOfDiagram (lam : YoungDiagram) (h : lam.colLen 0 ≤ N) :
    partitionVectorDegree (partitionVectorOfDiagram N lam) = lam.card := by
  rw [← card_youngDiagram_eq_partitionVectorDegree, youngDiagram_partitionVectorOfDiagram lam h]

private theorem degrees_fit (lam mu nu : YoungDiagram) (hN : requiredVariables lam mu nu ≤ N)
    (hdeg : lam.card + mu.card ≤ N) :
    partitionVectorDegree (partitionVectorOfDiagram N lam) +
      partitionVectorDegree (partitionVectorOfDiagram N mu) ≤ N := by
  have hlam : lam.colLen 0 ≤ N := (le_max_left _ _).trans hN
  have hmu : mu.colLen 0 ≤ N := (le_max_of_le_right (le_max_left _ _)).trans hN
  rwa [degree_partitionVectorOfDiagram lam hlam, degree_partitionVectorOfDiagram mu hmu]

/-- The chosen finite alphabet retains all rows and is large enough for the input degree. -/
def structureCoeffAlphabet (lam mu nu : YoungDiagram) : ℕ :=
  max (requiredVariables lam mu nu) (lam.card + mu.card)

theorem degree_add_le_structureCoeffAlphabet (lam mu nu : YoungDiagram) :
    let n := structureCoeffAlphabet lam mu nu
    partitionVectorDegree (partitionVectorOfDiagram n lam) +
      partitionVectorDegree (partitionVectorOfDiagram n mu) ≤ n :=
  degrees_fit lam mu nu (le_max_left _ _) (le_max_right _ _)

/-- The stable regular lift of a diagram-indexed Macdonald structure coefficient. -/
def stableLocalStructureCoeff (lam mu nu : YoungDiagram) : LocalRing JackField :=
  let n := structureCoeffAlphabet lam mu nu
  localStructureCoeff (partitionVectorOfDiagram n lam) (partitionVectorOfDiagram n mu)
    (partitionVectorOfDiagram n nu)

/-- The stable monic Jack structure coefficient, indexed by the three diagrams. -/
def stableJackStructureCoeff (lam mu nu : YoungDiagram) : JackField :=
  residue (stableLocalStructureCoeff lam mu nu)

theorem toRatFunc_stableLocalStructureCoeff (lam mu nu : YoungDiagram) :
    toRatFunc (stableLocalStructureCoeff lam mu nu) =
      jackFieldMap (stableStructureCoeff lam mu nu) := by
  let n := structureCoeffAlphabet lam mu nu
  have hn : requiredVariables lam mu nu ≤ n := le_max_left _ _
  unfold stableLocalStructureCoeff
  rw [toRatFunc_localStructureCoeff _ _ _ (degree_add_le_structureCoeffAlphabet lam mu nu),
    structureCoeff_ofDiagram_eq_stable lam mu nu n hn]

/-- Every stable alphabet computes the same regular lift. -/
theorem localStructureCoeff_ofDiagram_eq_stable (lam mu nu : YoungDiagram)
    (hN : requiredVariables lam mu nu ≤ N) (hdeg : lam.card + mu.card ≤ N) :
    localStructureCoeff (partitionVectorOfDiagram N lam) (partitionVectorOfDiagram N mu)
      (partitionVectorOfDiagram N nu) = stableLocalStructureCoeff lam mu nu := by
  apply toRatFunc_injective
  rw [toRatFunc_localStructureCoeff _ _ _ (degrees_fit lam mu nu hN hdeg),
    structureCoeff_ofDiagram_eq_stable lam mu nu N hN, toRatFunc_stableLocalStructureCoeff]

/-- The stable coefficient is the product coordinate in every sufficiently large alphabet. -/
theorem jackStructureCoeff_ofDiagram_eq_stable (lam mu nu : YoungDiagram)
    (hN : requiredVariables lam mu nu ≤ N) (hdeg : lam.card + mu.card ≤ N) :
    jackStructureCoeff (partitionVectorOfDiagram N lam) (partitionVectorOfDiagram N mu)
      (partitionVectorOfDiagram N nu) = stableJackStructureCoeff lam mu nu := by
  rw [← residue_localStructureCoeff, localStructureCoeff_ofDiagram_eq_stable lam mu nu hN hdeg]
  rfl

/-- Vanishing of the Macdonald coefficient carries over to the Jack coefficient. -/
theorem stableJackStructureCoeff_eq_zero_of_macdonald_eq_zero (lam mu nu : YoungDiagram)
    (h : stableStructureCoeff lam mu nu = 0) : stableJackStructureCoeff lam mu nu = 0 := by
  have hloc : stableLocalStructureCoeff lam mu nu = 0 := by
    apply toRatFunc_injective
    rw [toRatFunc_stableLocalStructureCoeff, h, map_zero, map_zero]
  rw [stableJackStructureCoeff, hloc, map_zero]

end QtSelection.Jack
