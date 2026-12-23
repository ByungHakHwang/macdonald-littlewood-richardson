import QtSelection.Macdonald.Duality.ConjugateIndex
import QtSelection.Macdonald.Pairing
import QtSelection.Macdonald.PowerSumPairing.Orthogonality

/-!
# The orthogonal Macdonald basis in a stable alphabet

In degree at most the size of the alphabet, the Macdonald P basis and the
monomial basis are indexed by all partitions of the degree. Both live in
the homogeneous submodule used by the generating and power-sum bases.
-/

noncomputable section

namespace QtSelection.Macdonald

open MvPolynomial PartitionDivision.Macdonald YoungDiagram
open scoped TauCeti.DominanceOrder

variable {N d : ℕ}

local notation "𝕂" => FractionRing (MvPolynomial (Fin 2) ℚ)

/-- The monomial basis indexed by all partitions of degree `d`. -/
def stableMonomialBasis (K : Type*) [CommSemiring K] (h : d ≤ N) :
    Module.Basis d.Partition K (TauCeti.symmetricHomogeneousSubmodule (Fin N) K d) :=
  (TauCeti.msymmBasis (Fin N) K d).reindex (unrestrictedPartitions N d h)

@[simp]
theorem coe_stableMonomialBasis (K : Type*) [CommSemiring K] (h : d ≤ N) (p : d.Partition) :
    (stableMonomialBasis K h p : MvPolynomial (Fin N) K) = msymmVec K (partitionIndex N p) := by
  rw [stableMonomialBasis, Module.Basis.reindex_apply, coe_msymmBasis_stable h]
  rfl

/-- The actual Macdonald P basis, indexed by partitions and on the submodule
used by the generating basis. -/
def stableMacdonaldPBasis (h : d ≤ N) :
    Module.Basis d.Partition 𝕂 (TauCeti.symmetricHomogeneousSubmodule (Fin N) 𝕂 d) :=
  ((macdonaldPBasis N d).map (finiteHomogeneousEquiv N d)).reindex
    (stablePartitionVectorEquiv h).symm

@[simp]
theorem coe_stableMacdonaldPBasis (h : d ≤ N) (p : d.Partition) :
    (stableMacdonaldPBasis h p : MvPolynomial (Fin N) 𝕂) = macdonaldP (partitionIndex N p) := by
  rw [stableMacdonaldPBasis, Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.map_apply]
  exact coe_macdonaldPBasis N d (stablePartitionVectorEquiv h p)

/-- A dominance-lower span in the polynomial ring restricts to the same span
in the symmetric homogeneous submodule. -/
theorem mem_span_stableMonomialBasis_lower_of_coe_mem_span_dominance
    {K : Type*} [Field K] (h : d ≤ N) (p : d.Partition)
    {x : TauCeti.symmetricHomogeneousSubmodule (Fin N) K d}
    (hx : (x : MvPolynomial (Fin N) K) ∈ Submodule.span K (msymmVec K ''
      dominanceLowerPartitionVectors (partitionVectorDegree (partitionIndex N p))
        (partitionIndex N p))) :
    x ∈ Submodule.span K (stableMonomialBasis K h '' Set.Iio p) := by
  let V := TauCeti.symmetricHomogeneousSubmodule (Fin N) K d
  apply (Submodule.apply_mem_span_image_iff_mem_span (f := V.subtype) V.injective_subtype).mp
  apply (Submodule.span_le.mpr ?_) hx
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨q, heq⟩ := (stablePartitionVectorEquiv h).surjective
    ⟨v, hv.1.trans (degree_partitionIndex h p)⟩
  have heq' : partitionIndex N q = v := congrArg Subtype.val heq
  subst v
  have hlt : q < p := (partitionIndex_mem_dominanceLower_iff h p q).mp hv
  exact Submodule.subset_span
    ⟨stableMonomialBasis K h q, ⟨q, hlt, rfl⟩, coe_stableMonomialBasis K h q⟩

/-- The actual stable P family is lower-unitriangular for dominance. -/
theorem stableMacdonaldPBasis_sub_mem_span_lower (h : d ≤ N) (p : d.Partition) :
    stableMacdonaldPBasis h p - stableMonomialBasis 𝕂 h p ∈
      Submodule.span 𝕂 (stableMonomialBasis 𝕂 h '' Set.Iio p) := by
  apply mem_span_stableMonomialBasis_lower_of_coe_mem_span_dominance h p
  rw [Submodule.coe_sub, coe_stableMacdonaldPBasis, coe_stableMonomialBasis]
  exact macdonaldP_sub_msymmVec_mem_span_dominance (partitionIndex N p)

/-- Orthogonality of stable P in the Macdonald pairing used by the generating basis. -/
theorem stableMacdonaldPBasis_pairing_eq_zero_of_ne (h : d ≤ N)
    {p q : d.Partition} (hne : p ≠ q) :
    macdonaldPairing (isUnit_det_macdonaldGFamily_fractionRing (σ := Fin N) (n := d))
      (stableMacdonaldPBasis h p) (stableMacdonaldPBasis h q) = 0 := by
  rw [stableMacdonaldPBasis, Module.Basis.reindex_apply, Module.Basis.reindex_apply,
    Equiv.symm_symm, Module.Basis.map_apply, Module.Basis.map_apply, ← finitePairing_apply]
  exact finitePairing_macdonaldPBasis_eq_zero_of_ne N d ((stablePartitionVectorEquiv h).injective.ne hne)

/-- The squared norm of stable P is nonzero. -/
theorem stableMacdonaldPBasis_pairing_self_ne_zero (h : d ≤ N) (p : d.Partition) :
    macdonaldPairing (isUnit_det_macdonaldGFamily_fractionRing (σ := Fin N) (n := d))
      (stableMacdonaldPBasis h p) (stableMacdonaldPBasis h p) ≠ 0 := by
  rw [stableMacdonaldPBasis, Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.map_apply,
    ← finitePairing_apply]
  exact finitePairing_macdonaldPBasis_self_ne_zero N d (stablePartitionVectorEquiv h p)

end QtSelection.Macdonald
