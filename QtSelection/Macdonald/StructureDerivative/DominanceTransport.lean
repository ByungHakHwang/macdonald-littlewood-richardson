import QtSelection.Macdonald.Dominance
import QtSelection.Macdonald.StructureDerivative.BasisJet

/-!
# Transporting dominance triangularity to the diagonal jets

The generic Macdonald polynomial has zero coefficients outside its
dominance-lower terms and its monic term. Injectivity of the regular lift
transports those zero and unit coefficients to the two diagonal components.
-/

noncomputable section

namespace QtSelection.Macdonald

open MvPolynomial FirstOrder PartitionDivision.Macdonald

attribute [local instance] RingHom.ker_isPrime

variable {N : ℕ}

private abbrev regularP (v : Nat.PartitionVector N) : MvPolynomial (Fin N) DiagonalLocalRing :=
  liftBasis diagonalSpecialization pieriDen_diagonalSpecialization_ne_zero v

private def diagonalJetMap : DiagonalLocalRing →+* DualNumber DiagonalField :=
  jet.comp diagonalLocalEquiv.toRingEquiv.toRingHom

private theorem macdonaldP_coeff_of_notLower (v u : Nat.PartitionVector N)
    (h : u ∉ dominanceLowerPartitionVectors (partitionVectorDegree v) v) :
    (macdonaldP v).coeff (partitionVectorFinsupp u) =
      if u = v then 1 else 0 := by
  have hspan := macdonaldP_sub_msymmVec_mem_span_dominance v
  have hz : macdonaldP v - msymmVec CoefficientField v ∈
      LinearMap.ker (lcoeff CoefficientField (partitionVectorFinsupp u)) := by
    apply (Submodule.span_le.mpr ?_) hspan
    rintro _ ⟨q, hq, rfl⟩
    have hn : q ≠ u := fun he => h (he ▸ hq)
    simp [LinearMap.mem_ker, lcoeff_apply, coeff_msymmVec_partitionVectorFinsupp, Ne.symm hn]
  have hdiff : (macdonaldP v - msymmVec CoefficientField v).coeff (partitionVectorFinsupp u) = 0 := hz
  rw [coeff_sub, sub_eq_zero, coeff_msymmVec_partitionVectorFinsupp] at hdiff
  exact hdiff

private theorem regularP_coeff_of_notLower (v u : Nat.PartitionVector N)
    (h : u ∉ dominanceLowerPartitionVectors (partitionVectorDegree v) v) :
    (regularP v).coeff (partitionVectorFinsupp u) = if u = v then 1 else 0 := by
  apply algebraMap_localization_fractionRing_injective diagonalSpecialization
  rw [← coeff_map, map_liftBasis, coe_basis, macdonaldP_coeff_of_notLower v u h]
  split <;> simp

private theorem macdonaldJet_snd_coeff_of_notLower (v u : Nat.PartitionVector N)
    (h : u ∉ dominanceLowerPartitionVectors (partitionVectorDegree v) v) :
    (macdonaldJet v).snd.coeff (partitionVectorFinsupp u) = 0 := by
  rw [macdonaldJet, splitDualCoefficients_snd_coeff, coeff_map, regularP_coeff_of_notLower v u h]
  split <;> simp

private theorem schurVec_coeff_of_notLower (v u : Nat.PartitionVector N)
    (h : u ∉ dominanceLowerPartitionVectors (partitionVectorDegree v) v) :
    (schurVec DiagonalField v).coeff (partitionVectorFinsupp u) = if u = v then 1 else 0 := by
  rw [← macdonaldJet_fst, macdonaldJet, splitDualCoefficients_fst_coeff, coeff_map,
    regularP_coeff_of_notLower v u h]
  split <;> simp

theorem macdonaldJet_snd_isSymmetric (v : Nat.PartitionVector N) :
    (macdonaldJet v).snd.IsSymmetric := by
  let p := MvPolynomial.map diagonalJetMap (regularP v)
  have hs : p.IsSymmetric :=
    (liftBasis diagonalSpecialization pieriDen_diagonalSpecialization_ne_zero v).2.map diagonalJetMap
  intro π
  have hp := congrArg (fun z => (splitDualCoefficients z).snd) (hs π)
  rw [splitDualCoefficients_rename, mapDualRingHom_apply, parts_snd] at hp
  exact hp

/-- The first-order Macdonald vector has only dominance-smaller monomial terms. -/
theorem macdonaldJet_snd_mem_span_dominance (v : Nat.PartitionVector N) :
    (macdonaldJet v).snd ∈ Submodule.span DiagonalField
      (msymmVec DiagonalField '' dominanceLowerPartitionVectors (partitionVectorDegree v) v) := by
  refine (macdonaldJet_snd_isSymmetric v).mem_span_msymmVec fun u hu => ?_
  by_contra h
  exact (mem_support_iff.mp hu) (macdonaldJet_snd_coeff_of_notLower v u h)

/-- Schur monic dominance-triangularity also follows by specialization of the
generic Macdonald monic dominance-triangularity theorem. -/
theorem schurVec_sub_msymmVec_mem_span_dominance (v : Nat.PartitionVector N) :
    schurVec DiagonalField v - msymmVec DiagonalField v ∈ Submodule.span DiagonalField
      (msymmVec DiagonalField '' dominanceLowerPartitionVectors (partitionVectorDegree v) v) := by
  have hs : (schurVec DiagonalField v).IsSymmetric := by
    rw [← coe_schurBasis]
    exact (schurBasis N DiagonalField v).2
  refine (hs.sub (msymmVec_isSymmetric DiagonalField v)).mem_span_msymmVec fun u hu => ?_
  by_contra h
  exact (mem_support_iff.mp hu) (by
    rw [coeff_sub, schurVec_coeff_of_notLower v u h, coeff_msymmVec_partitionVectorFinsupp, sub_self])

end QtSelection.Macdonald
