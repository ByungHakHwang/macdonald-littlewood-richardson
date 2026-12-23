import QtSelection.Macdonald.StructureDerivative.BasisJet
import QtSelection.Macdonald.KernelJet.Pairing
import QtSelection.Macdonald.Pairing

/-!
# Orthogonality of the first-order Macdonald basis

Each regular basis vector lies in the symmetric homogeneous submodule over the
diagonal local ring. Orthogonality over the fraction field therefore descends
to the local pairing and is preserved by first-order specialization.
-/

noncomputable section

namespace QtSelection.Macdonald

open PartitionDivision.Macdonald FirstOrder MvPolynomial

attribute [local instance] RingHom.ker_isPrime

variable {N d : ℕ}

private def localMacdonaldPolynomial (v : Nat.PartitionVector N) :
    MvPolynomial (Fin N) DiagonalLocal :=
  MvPolynomial.map diagonalLocalEquiv.toRingEquiv.toRingHom
    (liftBasis diagonalSpecialization pieriDen_diagonalSpecialization_ne_zero v :
      MvPolynomial (Fin N) DiagonalLocalRing)

private theorem toParameterField_localMacdonaldPolynomial (v : Nat.PartitionVector N) :
    MvPolynomial.map toParameterField (localMacdonaldPolynomial v) = macdonaldP v := by
  rw [localMacdonaldPolynomial, MvPolynomial.map_map]
  have hcomp : toParameterField.comp diagonalLocalEquiv.toRingEquiv.toRingHom =
      algebraMap DiagonalLocalRing CoefficientField :=
    RingHom.ext toParameterField_diagonalLocalEquiv
  rw [hcomp, map_liftBasis, coe_basis]

/-- The regular Macdonald lift as a homogeneous symmetric polynomial. -/
def homogeneousMacdonaldLocal (h : d ≤ N) (p : d.Partition) :
    TauCeti.symmetricHomogeneousSubmodule (Fin N) DiagonalLocal d := by
  refine ⟨localMacdonaldPolynomial (partitionIndex N p), ?_⟩
  apply TauCeti.mem_symmetricHomogeneousSubmodule.mpr
  constructor
  · unfold localMacdonaldPolynomial
    exact (liftBasis diagonalSpecialization pieriDen_diagonalSpecialization_ne_zero
      (partitionIndex N p)).2.map _
  · apply IsHomogeneous.of_map toParameterField_injective
    rw [toParameterField_localMacdonaldPolynomial]
    let i : {v : Nat.PartitionVector N // partitionVectorDegree v = d} :=
      ⟨partitionIndex N p, degree_partitionIndex h p⟩
    have hp := (MvPolynomial.mem_symmetricHomogeneousSubmodule.mp
      (macdonaldPBasis N d i).2).2
    rwa [coe_macdonaldPBasis] at hp

/-- The first-order evaluation of the homogeneous symmetric Macdonald lift. -/
def homogeneousMacdonaldJet (h : d ≤ N) (p : d.Partition) :
    TauCeti.symmetricHomogeneousSubmodule (Fin N) (DualNumber DiagonalField) d :=
  KernelJet.mapHomogeneous N d jet (homogeneousMacdonaldLocal h p)

theorem split_homogeneousMacdonaldJet (h : d ≤ N) (p : d.Partition) :
    splitDualCoefficients
      (homogeneousMacdonaldJet h p : MvPolynomial (Fin N) (DualNumber DiagonalField)) =
    macdonaldJet (partitionIndex N p) := by
  change splitDualCoefficients (MvPolynomial.map jet
    (localMacdonaldPolynomial (partitionIndex N p))) = _
  rw [localMacdonaldPolynomial, MvPolynomial.map_map, macdonaldJet]

private theorem mapHomogeneous_localMacdonald (h : d ≤ N) (p : d.Partition) :
    KernelJet.mapHomogeneous N d toParameterField (homogeneousMacdonaldLocal h p) =
      finiteHomogeneousEquiv N d
        (macdonaldPBasis N d ⟨partitionIndex N p, degree_partitionIndex h p⟩) := by
  apply Subtype.ext
  change MvPolynomial.map toParameterField (localMacdonaldPolynomial (partitionIndex N p)) =
    (macdonaldPBasis N d ⟨partitionIndex N p, degree_partitionIndex h p⟩ :
      MvPolynomial (Fin N) CoefficientField)
  rw [toParameterField_localMacdonaldPolynomial, coe_macdonaldPBasis]

/-- Distinct Macdonald vectors are orthogonal for the first-order pairing. -/
theorem jetPairing_homogeneousMacdonaldJet_eq_zero_of_ne (h : d ≤ N)
    {p q : d.Partition} (hpq : p ≠ q) :
    KernelJet.jetPairing N d (homogeneousMacdonaldJet h p) (homogeneousMacdonaldJet h q) = 0 := by
  have hidx : (⟨partitionIndex N p, degree_partitionIndex h p⟩ :
      {v : Nat.PartitionVector N // partitionVectorDegree v = d}) ≠
    ⟨partitionIndex N q, degree_partitionIndex h q⟩ := by
    intro heq
    exact hpq (partitionIndex_injective h (congrArg Subtype.val heq))
  have hlocal : KernelJet.localPairing N d (homogeneousMacdonaldLocal h p)
      (homogeneousMacdonaldLocal h q) = 0 := by
    apply toParameterField_injective
    rw [map_zero, KernelJet.toParameterField_localPairing, mapHomogeneous_localMacdonald,
      mapHomogeneous_localMacdonald]
    exact (finitePairing_apply N d _ _).symm.trans
      (finitePairing_macdonaldPBasis_eq_zero_of_ne N d hidx)
  unfold homogeneousMacdonaldJet
  rw [← KernelJet.jet_localPairing, hlocal, map_zero]

end QtSelection.Macdonald
