import QtSelection.Macdonald.Duality.PQ

/-!
# Exchange of parameters and transpose of structure coefficients

Macdonald duality, multiplicativity, and the normalized dual pairing give
the transpose relation between stable structure coefficients.
-/

noncomputable section

namespace QtSelection.Macdonald

open MvPolynomial YoungDiagram PartitionDivision.Macdonald

variable {N d e : ℕ}

private abbrev SymHom (N d : ℕ) := TauCeti.symmetricHomogeneousSubmodule (Fin N) QTField d

/-- The squared norm of a stable monic Macdonald vector in the generic pairing. -/
def stableMacdonaldNorm (h : d ≤ N) (p : d.Partition) : QTField :=
  KernelJet.genericPairing N d (stableMacdonaldPBasis h p) (stableMacdonaldPBasis h p)

theorem stableMacdonaldNorm_ne_zero (h : d ≤ N) (p : d.Partition) :
    stableMacdonaldNorm h p ≠ 0 := stableMacdonaldPBasis_pairing_self_ne_zero h p

/-- The generic Macdonald map commutes with stable homogeneous multiplication. -/
theorem genericOmega_mul (h : d + e ≤ N) (x : SymHom N d) (y : SymHom N e) :
    genericOmega h (multiplyHomogeneous N d e x y) =
      multiplyHomogeneous N d e (genericOmega (by omega) x) (genericOmega (by omega) y) :=
  omegaHomogeneous_mul N d e h qParameter tParameter
    one_sub_qParameter_pow_ne_zero one_sub_tParameter_pow_ne_zero
    (fun _ _ ↦ isUnit_det_macdonaldGFamily_fractionRing) x y

private theorem structureCoeff_eq_coord_of_coe {n : ℕ} (lam mu : Nat.PartitionVector N)
    (nu : {v : Nat.PartitionVector N // partitionVectorDegree v = n})
    (p : MvPolynomial.symmetricHomogeneousSubmodule QTField (Fin N) n)
    (hp : (p : MvPolynomial (Fin N) QTField) = macdonaldP lam * macdonaldP mu)
    (hdeg : partitionVectorDegree lam + partitionVectorDegree mu = n) :
    structureCoeff lam mu nu.1 = (macdonaldPBasis N n).repr p nu := by
  subst n
  have hP : p = homogeneousProduct lam mu := Subtype.ext hp
  rw [hP]
  exact structureCoeff_eq_homogeneous_coord _ _ _

private theorem stableStructureCoeff_eq_coord (h : d + e ≤ N)
    (lam : d.Partition) (mu : e.Partition) (nu : (d + e).Partition) :
    stableStructureCoeff (ofPartition lam) (ofPartition mu) (ofPartition nu) =
      (stableMacdonaldPBasis h).repr
        (multiplyHomogeneous N d e (stableMacdonaldPBasis (by omega) lam)
          (stableMacdonaldPBasis (by omega) mu)) nu := by
  have hlam : (ofPartition lam).colLen 0 ≤ N :=
    (colLen_zero_le_card _).trans ((card_ofPartition lam).le.trans (by omega))
  have hmu : (ofPartition mu).colLen 0 ≤ N :=
    (colLen_zero_le_card _).trans ((card_ofPartition mu).le.trans (by omega))
  have hnu : (ofPartition nu).colLen 0 ≤ N :=
    (colLen_zero_le_card _).trans ((card_ofPartition nu).le.trans h)
  rw [← structureCoeff_ofDiagram_eq_stable _ _ _ N (by
    simpa only [requiredVariables, max_le_iff] using And.intro hlam (And.intro hmu hnu))]
  set z := multiplyHomogeneous N d e (stableMacdonaldPBasis (by omega) lam)
          (stableMacdonaldPBasis (by omega) mu)
  rw [stableMacdonaldPBasis, Module.Basis.repr_reindex_apply, Equiv.symm_symm]
  change structureCoeff (partitionIndex N lam) (partitionIndex N mu) (partitionIndex N nu) =
    (macdonaldPBasis N (d + e)).repr ((finiteHomogeneousEquiv N (d + e)).symm z)
      (stablePartitionVectorEquiv h nu)
  refine structureCoeff_eq_coord_of_coe (partitionIndex N lam) (partitionIndex N mu)
    (stablePartitionVectorEquiv h nu) ((finiteHomogeneousEquiv N (d + e)).symm z) ?_ ?_
  · change (stableMacdonaldPBasis (by omega : d ≤ N) lam : MvPolynomial (Fin N) QTField) *
      (stableMacdonaldPBasis (by omega : e ≤ N) mu : MvPolynomial (Fin N) QTField) = _
    rw [coe_stableMacdonaldPBasis, coe_stableMacdonaldPBasis]
  · rw [degree_partitionIndex (by omega : d ≤ N), degree_partitionIndex (by omega : e ≤ N)]

private theorem genericPairing_stableMacdonaldPBasis_coord (h : d ≤ N) (x : SymHom N d)
    (p : d.Partition) :
    KernelJet.genericPairing N d x (stableMacdonaldPBasis h p) =
      (stableMacdonaldPBasis h).repr x p * stableMacdonaldNorm h p := by
  rw [stableMacdonaldNorm, stableMacdonaldPBasis, Module.Basis.reindex_apply,
    Module.Basis.repr_reindex_apply, Equiv.symm_symm, Module.Basis.map_apply]
  have hc := finitePairing_eq_coordinate_mul_norm N d ((finiteHomogeneousEquiv N d).symm x)
    (stablePartitionVectorEquiv h p)
  rwa [finitePairing_apply, finitePairing_apply, LinearEquiv.apply_symm_apply] at hc

/-- Pairing the product of two stable monic vectors with an output monic
vector multiplies the structure coefficient by the output squared norm. -/
theorem genericPairing_multiply_stableMacdonaldPBasis (h : d + e ≤ N)
    (lam : d.Partition) (mu : e.Partition) (nu : (d + e).Partition) :
    KernelJet.genericPairing N (d + e)
      (multiplyHomogeneous N d e (stableMacdonaldPBasis (by omega) lam)
        (stableMacdonaldPBasis (by omega) mu)) (stableMacdonaldPBasis h nu) =
      stableStructureCoeff (ofPartition lam) (ofPartition mu) (ofPartition nu) *
        stableMacdonaldNorm h nu := by
  rw [genericPairing_stableMacdonaldPBasis_coord, ← stableStructureCoeff_eq_coord h]

private theorem genericPairing_stableMacdonaldQ_coord (h : d ≤ N) (x : SymHom N d)
    (p : d.Partition) :
    KernelJet.genericPairing N d x (stableMacdonaldQ h p) = (stableMacdonaldPBasis h).repr x p := by
  change KernelJet.genericPairing N d x ((stableMacdonaldNorm h p)⁻¹ • stableMacdonaldPBasis h p) = _
  rw [map_smul, smul_eq_mul, genericPairing_stableMacdonaldPBasis_coord, ← mul_assoc,
    mul_comm (stableMacdonaldNorm h p)⁻¹, mul_assoc,
    inv_mul_cancel₀ (stableMacdonaldNorm_ne_zero h p), mul_one]

private theorem swappedPairing_multiply_stableSwappedMacdonaldPBasis (h : d + e ≤ N)
    (lam : d.Partition) (mu : e.Partition) (nu : (d + e).Partition) :
    swappedPairing N (d + e)
        (multiplyHomogeneous N d e (stableSwappedMacdonaldPBasis (by omega) lam)
          (stableSwappedMacdonaldPBasis (by omega) mu)) (stableSwappedMacdonaldPBasis h nu) =
      swapQTParameters (stableStructureCoeff (ofPartition lam) (ofPartition mu) (ofPartition nu) *
        stableMacdonaldNorm h nu) := by
  have hp (k : ℕ) (hk : k ≤ N) (p : k.Partition) :
      stableSwappedMacdonaldPBasis hk p =
        KernelJet.mapHomogeneous N k swapQTParameters.toRingHom (stableMacdonaldPBasis hk p) := by
    rw [stableSwappedMacdonaldPBasis_apply, swappedMacdonaldPVector, stableMacdonaldPBasis,
      Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.map_apply]
  rw [hp _ _ lam, hp _ _ mu, hp _ _ nu]
  let z := multiplyHomogeneous N d e (stableMacdonaldPBasis (by omega) lam)
      (stableMacdonaldPBasis (by omega) mu)
  have hz : multiplyHomogeneous N d e
        (KernelJet.mapHomogeneous N d swapQTParameters.toRingHom (stableMacdonaldPBasis (by omega) lam))
        (KernelJet.mapHomogeneous N e swapQTParameters.toRingHom (stableMacdonaldPBasis (by omega) mu)) =
      KernelJet.mapHomogeneous N (d + e) swapQTParameters.toRingHom z := by
    apply Subtype.ext
    let f := swapQTParameters.toRingHom
    let a : MvPolynomial (Fin N) QTField := stableMacdonaldPBasis (by omega : d ≤ N) lam
    let b : MvPolynomial (Fin N) QTField := stableMacdonaldPBasis (by omega : e ≤ N) mu
    change MvPolynomial.map f a * MvPolynomial.map f b = MvPolynomial.map f (a * b)
    exact (map_mul _ _ _).symm
  rw [hz, swappedPairing_mapHomogeneous, genericPairing_stableMacdonaldPBasis_coord,
    ← stableStructureCoeff_eq_coord h]

/-- The stable norm agrees with that on the homogeneous eigenbasis. -/
theorem stableMacdonaldNorm_eq_finitePairing (h : d ≤ N) (p : d.Partition) :
    stableMacdonaldNorm h p = finitePairing N d
      (macdonaldPBasis N d (stablePartitionVectorEquiv h p))
      (macdonaldPBasis N d (stablePartitionVectorEquiv h p)) := by
  rw [stableMacdonaldNorm, stableMacdonaldPBasis, Module.Basis.reindex_apply,
    Equiv.symm_symm, Module.Basis.map_apply]
  rfl

/-- The squared norms of conjugate monic vectors at exchanged parameters are reciprocal. -/
theorem swap_stableMacdonaldNorm_conjugate (h : d ≤ N) (p : d.Partition) :
    swapQTParameters (stableMacdonaldNorm h p.conjugate) = (stableMacdonaldNorm h p)⁻¹ := by
  have hPair := genericOmega_preserves_pairing h (stableMacdonaldQ h p) (stableMacdonaldQ h p)
  rw [genericOmega_stableMacdonaldQ, stableSwappedMacdonaldPBasis_apply,
    swappedPairing_PVector_eq] at hPair
  rw [stableMacdonaldNorm_eq_finitePairing h p.conjugate, hPair,
    genericPairing_stableMacdonaldQ_coord]
  change ((stableMacdonaldPBasis h).repr
    ((stableMacdonaldNorm h p)⁻¹ • stableMacdonaldPBasis h p)) p = _
  simp [Module.Basis.repr_self]

/-- Conjugating all three partitions and exchanging parameters multiplies the
stable structure coefficient by the two input squared norms and the reciprocal
of the output squared norm. -/
theorem stableStructureCoeff_transpose_norm_ratio (h : d + e ≤ N)
    (lam : d.Partition) (mu : e.Partition) (nu : (d + e).Partition) :
    stableStructureCoeff (ofPartition lam) (ofPartition mu) (ofPartition nu) =
      (stableMacdonaldNorm (by omega : d ≤ N) lam * stableMacdonaldNorm (by omega : e ≤ N) mu /
        stableMacdonaldNorm h nu) *
      swapQTParameters (stableStructureCoeff (ofPartition lam.conjugate)
        (ofPartition mu.conjugate) (ofPartition nu.conjugate)) := by
  let x := multiplyHomogeneous N d e (stableMacdonaldPBasis (by omega) lam)
      (stableMacdonaldPBasis (by omega) mu)
  have hx := genericOmega_preserves_pairing h x (stableMacdonaldQ h nu)
  rw [genericPairing_stableMacdonaldQ_coord, ← stableStructureCoeff_eq_coord h,
    genericOmega_stableMacdonaldQ] at hx
  dsimp only [x] at hx
  rw [genericOmega_mul h, genericOmega_stableMacdonaldP, genericOmega_stableMacdonaldP] at hx
  change swappedPairing N (d + e)
    (multiplyHomogeneous N d e
      (stableMacdonaldNorm (by omega : d ≤ N) lam • stableSwappedMacdonaldPBasis (by omega) lam.conjugate)
      (stableMacdonaldNorm (by omega : e ≤ N) mu • stableSwappedMacdonaldPBasis (by omega) mu.conjugate))
    (stableSwappedMacdonaldPBasis h nu.conjugate) = _ at hx
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hx
  rw [swappedPairing_multiply_stableSwappedMacdonaldPBasis h, map_mul,
    swap_stableMacdonaldNorm_conjugate h nu] at hx
  rw [← hx, div_eq_mul_inv]
  ring

end QtSelection.Macdonald
