import QtSelection.Geometry.Character.CycleAverage
import QtSelection.Geometry.Character.KernelNormalization
import Mathlib.RepresentationTheory.Character

/-!
# The block character average in power-sum coordinates

Power-sum multiplication concatenates the parts of the indices. The two
block averages therefore give the diagonal pairing of the product of the
two input Frobenius characteristics with the output characteristic.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open scoped Nat

variable {α β K : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Field K]

/-- The union of two partitions, expressed in the degree of the sum of the two index types. -/
def blockPartition (ρ : (Fintype.card α).Partition) (κ : (Fintype.card β).Partition) :
    (Fintype.card (α ⊕ β)).Partition where
  parts := ρ.parts + κ.parts
  parts_pos := by
    intro r hr
    exact (Multiset.mem_add.mp hr).elim ρ.parts_pos κ.parts_pos
  parts_sum := by rw [Multiset.sum_add, ρ.parts_sum, κ.parts_sum, Fintype.card_sum]

theorem partition_sumCongr (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    (Equiv.Perm.sumCongr σ τ).partition = blockPartition σ.partition τ.partition :=
  Nat.Partition.ext (partition_parts_sumCongr σ τ)

/-- Value of a symmetric-group character on the class indexed by a partition. -/
def partitionTrace {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : Representation K (Equiv.Perm α) V) (p : (Fintype.card α).Partition) : K :=
  ρ.character (Classical.choose (partition_surjective p))

@[simp] theorem partitionTrace_partition {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : Representation K (Equiv.Perm α) V) (σ : Equiv.Perm α) :
    partitionTrace ρ σ.partition = ρ.character σ := by
  let representative := Classical.choose (partition_surjective (α := α) σ.partition)
  have hpart : representative.partition = σ.partition :=
    Classical.choose_spec (partition_surjective (α := α) σ.partition)
  obtain ⟨h, hh⟩ := isConj_iff.mp (Equiv.Perm.partition_eq_of_isConj.mpr hpart)
  exact (ρ.char_conj representative h).symm.trans (congrArg ρ.character hh)

/-- The power-sum coordinates of the Frobenius characteristic of a class function. -/
def frobeniusCoefficients {n : ℕ} (χ : n.Partition → K) (ρ : n.Partition) : K :=
  (partitionZ ρ : K)⁻¹ * χ ρ

/-- Product of two homogeneous power-sum expansions, expressed in power-sum coordinates. -/
def powerSumBlockProduct (a : (Fintype.card α).Partition → K)
    (b : (Fintype.card β).Partition → K) (p : (Fintype.card (α ⊕ β)).Partition) : K :=
  ∑ ρ, ∑ κ, if blockPartition ρ κ = p then a ρ * b κ else 0

/-- The diagonal power-sum pairing with squared norm `z_ρ * w ρ`. -/
def diagonalPowerSumPairing {n : ℕ} (w a b : n.Partition → K) : K :=
  ∑ ρ, a ρ * (b ρ * ((partitionZ ρ : K) * w ρ))

variable [CharZero K]

omit [DecidableEq α] [DecidableEq β] [CharZero K] in
theorem diagonalPowerSumPairing_blockProduct
    (w b : (Fintype.card (α ⊕ β)).Partition → K)
    (a₁ : (Fintype.card α).Partition → K) (a₂ : (Fintype.card β).Partition → K) :
    diagonalPowerSumPairing w (powerSumBlockProduct a₁ a₂) b =
      ∑ ρ, ∑ κ, a₁ ρ * a₂ κ *
        (b (blockPartition ρ κ) * ((partitionZ (blockPartition ρ κ) : K) *
          w (blockPartition ρ κ))) := by
  classical
  simp only [diagonalPowerSumPairing, powerSumBlockProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ => ?_
  simp [ite_mul, eq_comm (a := blockPartition ρ κ)]

/-- The weighted trace average over a Young subgroup is a diagonal pairing of
Frobenius characteristics in power-sum coordinates. -/
theorem weightedBlockAverage_eq_powerSumPairing
    (χ₁ : (Fintype.card α).Partition → K) (χ₂ : (Fintype.card β).Partition → K)
    (χ₃ w : (Fintype.card (α ⊕ β)).Partition → K) :
    ((((Fintype.card α)! : K) * ((Fintype.card β)! : K))⁻¹) *
      (∑ σ : Equiv.Perm α, ∑ τ : Equiv.Perm β,
        χ₁ σ.partition * χ₂ τ.partition * χ₃ (Equiv.Perm.sumCongr σ τ).partition *
          w (Equiv.Perm.sumCongr σ τ).partition) =
      diagonalPowerSumPairing w
        (powerSumBlockProduct (frobeniusCoefficients χ₁) (frobeniusCoefficients χ₂))
        (frobeniusCoefficients χ₃) := by
  classical
  simp only [partition_sumCongr]
  rw [diagonalPowerSumPairing_blockProduct]
  have h := average_by_partitions (K := K) fun ρ κ =>
    χ₁ ρ * χ₂ κ * χ₃ (blockPartition ρ κ) * w (blockPartition ρ κ)
  simp only [smul_eq_mul] at h
  rw [h]
  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun κ _ => ?_
  have hz : (partitionZ (blockPartition ρ κ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (partitionZ_pos (blockPartition ρ κ)).ne'
  simp only [frobeniusCoefficients, mul_inv]
  field_simp

/-- Dividing the alphabets in the sign-Koszul pairing gives the Macdonald pairing times
the common Laurent monomial of the degree. -/
theorem koszulPairing_plethystic {n : ℕ} (q t : K) (a b : n.Partition → K)
    (ht : t ≠ 0) :
    diagonalPowerSumPairing (fun ρ => (ρ.parts.map (koszulCycleWeight q t)).prod)
      (fun ρ => (ρ.parts.map (plethysticCycleScale t)).prod * a ρ)
      (fun ρ => (ρ.parts.map (plethysticCycleScale t)).prod * b ρ) =
      ((-1 : K) ^ n * (t⁻¹) ^ n) * diagonalPowerSumPairing
        (fun ρ => QtSelection.Macdonald.powerSumPartsWeight q t ρ.parts) a b := by
  classical
  rw [diagonalPowerSumPairing, diagonalPowerSumPairing, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have h := cycle_product_normalization q t ρ.parts ht (fun _ hr => ρ.parts_pos hr)
  rw [ρ.parts_sum] at h
  calc
    _ = a ρ * (b ρ * (partitionZ ρ : K)) *
        ((ρ.parts.map (koszulCycleWeight q t)).prod *
          (ρ.parts.map (plethysticCycleScale t)).prod ^ 2) := by ring
    _ = _ := by rw [h]; ring

end QtSelection.Geometry.Character
