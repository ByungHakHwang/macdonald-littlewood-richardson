import QtSelection.Geometry.Character.HallClassFunction
import QtSelection.Geometry.Character.TanisakiFrobenius

/-!
# Complete symmetric products are genuine characters

The ungraded Tanisaki representation of a partition realizes its
complete symmetric product under the ordinary Frobenius correspondence.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.Character

open QtSelection.Macdonald QtSelection.Jack MvPolynomial YoungDiagram MonomialChart.Atlas
open PartitionDivision.Macdonald

variable (K α : Type u) [Field K] [CharZero K] [Fintype α] [DecidableEq α]

local notation "d" => Fintype.card α
local notation "G" => Equiv.Perm α

variable {N : ℕ}

/-- The complete symmetric product regarded as a stable homogeneous vector. -/
def hallCompleteVector (h : Fintype.card α ≤ N) (p : (d).Partition) :
    TauCeti.symmetricHomogeneousSubmodule (Fin N) K d :=
  macdonaldGFamily (Fin N) (0 : K) 0 d ((unrestrictedPartitions N d h).symm p)

omit [CharZero K] [DecidableEq α] in
@[simp]
theorem coe_hallCompleteVector (h : Fintype.card α ≤ N) (p : (d).Partition) :
    (hallCompleteVector K α h p : MvPolynomial (Fin N) K) = hsymmPart (Fin N) K p :=
  macdonaldGPart_zero_zero (σ := Fin N) p

private def completeLabelEquiv (p : (d).Partition) : α ≃ OrderedLabel.{u} (ofPartition p).card :=
  Fintype.equivOfCardEq (by simp)

/-- A genuine representation realizing the complete symmetric product. -/
def hallCompleteRepresentation (p : (d).Partition) : FDRep K G :=
  FDRep.of ((Column.tanisakiQuotientLabelRepresentation K (ofPartition p)).comp
    (completeLabelEquiv α p).permCongrHom.toMonoidHom)

omit [DecidableEq α] in
private theorem orbitRowExponent_ofPartition (p : (d).Partition) :
    Column.tanisakiOrbitRowExponent (ofPartition p) N =
      partitionVectorFinsupp (partitionIndex N p) := by
  ext j
  simp only [Column.tanisakiOrbitRowExponent, Finsupp.coe_equivFunOnFinite_symm,
    partitionVectorFinsupp_apply, partitionIndex, partitionVectorOfDiagram_apply]

theorem hallClassFunction_hallCompleteVector_apply (h : Fintype.card α ≤ N)
    (p : (d).Partition) (σ : G) :
    hallClassFunction K α h (hallCompleteVector K α h p) σ =
      (psumPart (Fin N) K σ.partition).coeff (TauCeti.partWeight (Fin N) p) := by
  let a (r : (d).Partition) : K :=
    (partitionZ r : K)⁻¹ * (psumPart (Fin N) K r).coeff (TauCeti.partWeight (Fin N) p)
  let b := parameterFreePowerBasis N d h K
  have hv : hallCompleteVector K α h p = b.equivFun.symm a := by
    rw [b.equivFun_symm_apply]
    apply Subtype.ext
    simp only [coe_hallCompleteVector, Submodule.coe_sum, Submodule.coe_smul, b,
      parameterFreePowerBasis_apply, a]
    exact Column.hsymmPart_eq_sum_coeff_partWeight_psumPart K h p
  rw [hallClassFunction_apply, hv, LinearEquiv.apply_symm_apply]
  change (partitionZ σ.partition : K) * ((partitionZ σ.partition : K)⁻¹ *
      (psumPart (Fin N) K σ.partition).coeff (TauCeti.partWeight (Fin N) p)) = _
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (partitionZ_pos σ.partition).ne'), one_mul]

theorem hallCompleteRepresentation_character (h : Fintype.card α ≤ N) (p : (d).Partition) :
    (hallCompleteRepresentation K α p).character =
      hallClassFunction K α h (hallCompleteVector K α h p) := by
  funext σ
  let D := ofPartition p
  let τ := (completeLabelEquiv α p).permCongr σ
  have ht : σ.partition.parts = τ.partition.parts :=
    (partition_parts_permCongr (completeLabelEquiv α p) σ).symm
  let z : Fin N → K := fun i ↦ (i.val : K)
  have hz : Function.Injective z := fun i j hij ↦ Fin.ext (Nat.cast_injective hij)
  have hD : D.colLen 0 ≤ N := by
    change (ofPartition p).colLen 0 ≤ N
    rw [YoungDiagram.colLen_zero_ofPartition]
    exact (partition_parts_card_le_degree p).trans h
  change LinearMap.trace K (Column.tanisakiQuotient K D)
    (Column.tanisakiQuotientRelabel K D τ).toLinearMap =
      hallClassFunction K α h (hallCompleteVector K α h p) σ
  rw [Column.trace_tanisakiQuotientRelabel_eq_orbit K D z hD hz τ,
    Column.trace_tanisakiOrbitFunctionsRelabel_eq_coeff_psumPart D τ K σ.partition ht]
  rw [hallClassFunction_hallCompleteVector_apply K α h p σ]
  have hf : (psumPart (Fin N) K σ.partition).IsSymmetric :=
    (TauCeti.mem_symmetricHomogeneousSubmodule.mp (powerSumVector (K := K) N σ.partition).property).1
  rw [orbitRowExponent_ofPartition α p, ← coeff_partWeight_fin hf]

omit [CharZero K] [DecidableEq α] in
/-- Young's rule in the stable symmetric space. -/
theorem hallCompleteVector_eq_sum_kostka (h : Fintype.card α ≤ N) (p : (d).Partition) :
    hallCompleteVector K α h p =
      ∑ q : (d).Partition, (TauCeti.kostkaNumber q p : K) • hallSchurVector K h q := by
  classical
  apply Subtype.ext
  simpa only [coe_hallCompleteVector, Submodule.coe_sum, Submodule.coe_smul, coe_hallSchurVector]
    using TauCeti.hsymmPart_eq_sum_kostkaNumber_smul_schurPoly (R := K) (Fin N) p

theorem hallCompleteRepresentation_character_eq_sum_kostka (h : Fintype.card α ≤ N) (p : (d).Partition) :
    (hallCompleteRepresentation K α p).character =
      ∑ q : (d).Partition, (TauCeti.kostkaNumber q p : K) • hallSchurClassFunction K α h q := by
  rw [hallCompleteRepresentation_character K α h p, hallCompleteVector_eq_sum_kostka]
  simp only [map_sum, map_smul, hallSchurClassFunction]

end QtSelection.Geometry.Character
