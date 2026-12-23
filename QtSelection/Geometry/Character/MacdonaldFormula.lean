import QtSelection.Geometry.Character.PolynomialRealization
import QtSelection.Macdonald.Duality.StructureCoefficients
import QtSelection.Macdonald.Norm.OmegaEvaluation

/-!
# The Macdonald expression in the sign-Koszul character

The two-block power-sum pairing of the three modified Macdonald characters
equals the hook-normalized structure coefficient and its signed Laurent
monomial. This application of the Macdonald norm is entirely in the
coefficient field.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open QtSelection.Macdonald MvPolynomial YoungDiagram

variable {N d e : ℕ}

/-- The symmetric-function statistic `n(λ)`: each cell contributes its
zero-based row index. -/
def diagramNStatistic (D : YoungDiagram) : ℕ := ∑ c ∈ D.cells, c.1

/-- Form a product in power-sum coordinates by concatenating the two
partitions of exponents. -/
def powerSumConvolution (a : d.Partition → QTField) (b : e.Partition → QTField)
    (p : (d + e).Partition) : QTField :=
  ∑ r, ∑ s, if concatenateParts r s = p then a r * b s else 0

private theorem powerSumVectorExpansion_convolution
    (a : d.Partition → QTField) (b : e.Partition → QTField) :
    powerSumVectorExpansion N (powerSumConvolution a b) =
      multiplyHomogeneous N d e (powerSumVectorExpansion N a) (powerSumVectorExpansion N b) := by
  classical
  calc
    _ = ∑ r, ∑ s, ∑ p, (if concatenateParts r s = p then a r * b s else 0) •
        powerSumVector N p := by
      simp only [powerSumVectorExpansion, powerSumConvolution, Finset.sum_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
    _ = ∑ r, ∑ s, (a r * b s) • powerSumVector N (concatenateParts r s) := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_eq_single (concatenateParts r s)]
      · rw [ite_eq_left rfl]
      · intro p _ hp
        rw [ite_eq_right (Ne.symm hp), zero_smul]
      · simp
    _ = _ := by
      simp only [powerSumVectorExpansion, map_sum, LinearMap.sum_apply, map_smul,
        LinearMap.smul_apply, Finset.smul_sum, smul_smul, multiplyHomogeneous_powerSumVector]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro r _
      rw [mul_comm (a r) (b s)]

private def shift {n : ℕ} (p : n.Partition) : QTField :=
  (p.parts.map (plethysticCycleScale tParameter)).prod

@[simp] private theorem shift_concat (r : d.Partition) (s : e.Partition) :
    shift (concatenateParts r s) = shift r * shift s := by
  simp only [shift, concatenateParts, Multiset.map_add, Multiset.prod_add]

private theorem convolution_rescale (c₁ c₂ : QTField) (a : d.Partition → QTField)
    (b : e.Partition → QTField) (p : (d + e).Partition) :
    powerSumConvolution (fun r ↦ c₁ * (shift r * a r)) (fun s ↦ c₂ * (shift s * b s)) p =
      (c₁ * c₂) * (shift p * powerSumConvolution a b p) := by
  simp only [powerSumConvolution, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  split_ifs with h
  · rw [← h, shift_concat]
    ring
  · simp

private theorem pairing_rescale {n : ℕ} (w a b : n.Partition → QTField) (c₁ c₂ : QTField) :
    diagonalPowerSumPairing w (fun r ↦ c₁ * a r) (fun s ↦ c₂ * b s) =
      (c₁ * c₂) * diagonalPowerSumPairing w a b := by
  simp only [diagonalPowerSumPairing, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private def modifiedScalar {n : ℕ} (p : n.Partition) : QTField :=
  (tParameter⁻¹) ^ diagramNStatistic (ofPartition p) * diagramLowerProduct (ofPartition p)

/-- The power-sum coordinates of the modified Macdonald symmetric function
at the parameters `(q,t⁻¹)`. -/
def modifiedMacdonaldCoords (h : d ≤ N) (p q : d.Partition) : QTField :=
  modifiedScalar p * (shift q * stableMacdonaldPowerCoords h p q)

private theorem powerSumVectorExpansion_stableMacdonaldPowerCoords (h : d ≤ N) (p : d.Partition) :
    powerSumVectorExpansion N (stableMacdonaldPowerCoords h p) = stableMacdonaldPBasis h p := by
  rw [stableMacdonaldPBasis_eq_vector, powerSumVectorExpansion, stableMacdonaldPowerCoords]
  simpa only [genericPowerSumBasis_apply] using
    (genericPowerSumBasis N d h).sum_repr (stableMacdonaldVector h p)

/-- The signed Koszul power-sum pairing of a product of two modified Macdonald functions with a
third one is an explicit multiple of the stable Macdonald structure coefficient. -/
theorem signKoszul_modifiedMacdonald_eq_structureCoeff (h : d + e ≤ N)
    (lam : d.Partition) (mu : e.Partition) (nu : (d + e).Partition) :
    diagonalPowerSumPairing (fun r ↦ (r.parts.map (koszulCycleWeight qParameter tParameter)).prod)
      (powerSumConvolution (modifiedMacdonaldCoords (by omega : d ≤ N) lam)
        (modifiedMacdonaldCoords (by omega : e ≤ N) mu)) (modifiedMacdonaldCoords h nu) =
      (-1 : QTField) ^ (d + e) *
        (tParameter⁻¹) ^ (d + e + diagramNStatistic (ofPartition lam) +
          diagramNStatistic (ofPartition mu) + diagramNStatistic (ofPartition nu)) *
        diagramLowerProduct (ofPartition lam) * diagramLowerProduct (ofPartition mu) *
        diagramUpperProduct (ofPartition nu) *
        stableStructureCoeff (ofPartition lam) (ofPartition mu) (ofPartition nu) := by
  let a := stableMacdonaldPowerCoords (by omega : d ≤ N) lam
  let b := stableMacdonaldPowerCoords (by omega : e ≤ N) mu
  let c := stableMacdonaldPowerCoords h nu
  have hRes : powerSumConvolution (modifiedMacdonaldCoords (by omega : d ≤ N) lam)
      (modifiedMacdonaldCoords (by omega : e ≤ N) mu) =
      fun p ↦ (modifiedScalar lam * modifiedScalar mu) * (shift p * powerSumConvolution a b p) := by
    funext p
    exact convolution_rescale _ _ a b p
  rw [hRes, show modifiedMacdonaldCoords h nu = fun p ↦ modifiedScalar nu * (shift p * c p) from rfl,
    pairing_rescale]
  change _ * diagonalPowerSumPairing _
    (fun q ↦ (q.parts.map (plethysticCycleScale tParameter)).prod * powerSumConvolution a b q)
    (fun q ↦ (q.parts.map (plethysticCycleScale tParameter)).prod * c q) = _
  rw [koszulPairing_plethystic qParameter tParameter _ _ tParameter_ne_zero,
    diagonalPowerSumPairing_macdonald N (d + e) h qParameter tParameter
      one_sub_qParameter_pow_ne_zero isUnit_det_macdonaldGFamily_fractionRing,
    powerSumVectorExpansion_convolution]
  dsimp only [a, b, c]
  rw [powerSumVectorExpansion_stableMacdonaldPowerCoords,
    powerSumVectorExpansion_stableMacdonaldPowerCoords,
    powerSumVectorExpansion_stableMacdonaldPowerCoords]
  change _ * (_ * KernelJet.genericPairing N (d + e)
    (multiplyHomogeneous N d e (stableMacdonaldPBasis (by omega : d ≤ N) lam)
      (stableMacdonaldPBasis (by omega : e ≤ N) mu)) (stableMacdonaldPBasis h nu)) = _
  rw [genericPairing_multiply_stableMacdonaldPBasis,
    stableMacdonaldNorm, stableMacdonaldPBasis_pairing_self_eq_hookNorm]
  simp only [modifiedScalar, pow_add]
  field_simp [diagramLowerProduct_ne_zero]

/-- Changing the index of a partition along a degree equality preserves its parts. -/
def partitionDegreeCongr {m n : ℕ} (h : m = n) : m.Partition ≃ n.Partition :=
  Equiv.cast (congrArg Nat.Partition h)

@[simp] theorem partitionDegreeCongr_parts {m n : ℕ} (h : m = n) (p : m.Partition) :
    (partitionDegreeCongr h p).parts = p.parts := by
  subst n
  rfl

@[simp] theorem partitionDegreeCongr_partitionZ {m n : ℕ} (h : m = n) (p : m.Partition) :
    partitionZ (partitionDegreeCongr h p) = partitionZ p := by
  subst n
  rfl

section Block

variable {α β : Type*} [Fintype α] [Fintype β]

local notation "D" => Fintype.card α
local notation "E" => Fintype.card β
local notation "S" => Fintype.card (α ⊕ β)
local notation "sumIndex" => partitionDegreeCongr (Fintype.card_sum (α := α) (β := β))

/-- The trace convolution on the disjoint union of two label sets agrees
with homogeneous multiplication after the cardinality identification. -/
theorem powerSumBlockProduct_eq_convolution
    (a : (D).Partition → QTField) (b : (E).Partition → QTField) (p : (S).Partition) :
    powerSumBlockProduct a b p = powerSumConvolution a b (sumIndex p) := by
  classical
  unfold powerSumBlockProduct powerSumConvolution
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have hi : sumIndex (blockPartition r s) = concatenateParts r s := by
    apply Nat.Partition.ext
    simp [blockPartition, concatenateParts]
  rw [← hi]
  simp only [(sumIndex).injective.eq_iff]

private theorem diagonalPowerSumPairing_sumIndex
    (w c : (D + E).Partition → QTField)
    (a : (D).Partition → QTField) (b : (E).Partition → QTField) :
    diagonalPowerSumPairing (fun p ↦ w (sumIndex p)) (powerSumBlockProduct a b)
        (fun p ↦ c (sumIndex p)) =
      diagonalPowerSumPairing w (powerSumConvolution a b) c := by
  let f (p : (D + E).Partition) := powerSumConvolution a b p *
    (c p * ((partitionZ p : QTField) * w p))
  calc
    _ = ∑ p : (S).Partition, f (sumIndex p) := by
      rw [diagonalPowerSumPairing]
      apply Finset.sum_congr rfl
      intro p _
      dsimp only [f]
      rw [powerSumBlockProduct_eq_convolution, partitionDegreeCongr_partitionZ]
    _ = _ := (sumIndex).sum_comp f

variable [DecidableEq α] [DecidableEq β]

/-- If the three class functions have the modified Macdonald Frobenius
coordinates, their weighted average is an explicit multiple of the stable
Macdonald structure coefficient. -/
theorem weightedBlockAverage_modifiedMacdonald_eq_structureCoeff (h : D + E ≤ N)
    (lam : (D).Partition) (mu : (E).Partition) (nu : (D + E).Partition)
    (χ₁ : (D).Partition → QTField) (χ₂ : (E).Partition → QTField) (χ₃ : (S).Partition → QTField)
    (h₁ : frobeniusCoefficients χ₁ = modifiedMacdonaldCoords (by omega : D ≤ N) lam)
    (h₂ : frobeniusCoefficients χ₂ = modifiedMacdonaldCoords (by omega : E ≤ N) mu)
    (h₃ : frobeniusCoefficients χ₃ = fun p ↦ modifiedMacdonaldCoords h nu (sumIndex p)) :
    (((Nat.factorial D : QTField) * (Nat.factorial E : QTField))⁻¹) *
      (∑ σ : Equiv.Perm α, ∑ τ : Equiv.Perm β,
        χ₁ σ.partition * χ₂ τ.partition * χ₃ (Equiv.Perm.sumCongr σ τ).partition *
          (((Equiv.Perm.sumCongr σ τ).partition).parts.map
            (koszulCycleWeight qParameter tParameter)).prod) =
      (-1 : QTField) ^ (D + E) *
        (tParameter⁻¹) ^ (D + E + diagramNStatistic (ofPartition lam) +
          diagramNStatistic (ofPartition mu) + diagramNStatistic (ofPartition nu)) *
        diagramLowerProduct (ofPartition lam) * diagramLowerProduct (ofPartition mu) *
        diagramUpperProduct (ofPartition nu) *
        stableStructureCoeff (ofPartition lam) (ofPartition mu) (ofPartition nu) := by
  classical
  rw [weightedBlockAverage_eq_powerSumPairing χ₁ χ₂ χ₃
    (fun p ↦ (p.parts.map (koszulCycleWeight qParameter tParameter)).prod), h₁, h₂, h₃]
  have hw : (fun p : (S).Partition ↦ (p.parts.map (koszulCycleWeight qParameter tParameter)).prod) =
      (fun p ↦ ((sumIndex p).parts.map (koszulCycleWeight qParameter tParameter)).prod) := by
    funext p
    rw [partitionDegreeCongr_parts]
  rw [hw, diagonalPowerSumPairing_sumIndex
    (fun r : (D + E).Partition ↦ (r.parts.map (koszulCycleWeight qParameter tParameter)).prod)
    (modifiedMacdonaldCoords h nu) (modifiedMacdonaldCoords (by omega : D ≤ N) lam)
    (modifiedMacdonaldCoords (by omega : E ≤ N) mu)]
  exact signKoszul_modifiedMacdonald_eq_structureCoeff h lam mu nu

theorem multiset_prod_powers (a : QTField) (s : Multiset ℕ) :
    (s.map fun r ↦ a ^ r).prod = a ^ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih => simp [ih, pow_add]

end Block

end QtSelection.Geometry.Character
