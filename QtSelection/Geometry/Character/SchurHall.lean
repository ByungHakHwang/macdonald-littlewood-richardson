import QtSelection.Geometry.Character.CycleAverage
import QtSelection.Jack.LocalPairing
import QtSelection.Jack.PowerCoordinates
import QtSelection.Macdonald.KernelJet.SchurMatrix

/-!
# Schur orthogonality for the ordinary Hall form

At the origin the Cauchy kernel is diagonal in the Schur basis. Comparing
its Gram matrix with the power-sum formula proves orthonormality with
the cycle centralizer weights over any characteristic-zero field.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open MvPolynomial TauCeti QtSelection.Macdonald QtSelection.Macdonald.KernelJet
open QtSelection.Jack

variable (K : Type*) [Field K] [CharZero K]

/-- The Schur vector in a stable finite alphabet. -/
def hallSchurVector {N d : ℕ} (h : d ≤ N) (p : d.Partition) :
    symmetricHomogeneousSubmodule (Fin N) K d :=
  schurPolyBasis (Fin N) K d ((unrestrictedPartitions N d h).symm p)

omit [CharZero K] in
@[simp]
theorem coe_hallSchurVector {N d : ℕ} (h : d ≤ N) (p : d.Partition) :
    (hallSchurVector K h p : MvPolynomial (Fin N) K) = schurPoly (Fin N) K p := by
  rw [hallSchurVector, coe_schurPolyBasis]
  rfl

/-- The power-sum coordinates of the ordinary Schur function. -/
def hallSchurPowerCoordinates {N d : ℕ} (h : d ≤ N) (p : d.Partition) : d.Partition → K :=
  (parameterFreePowerBasis N d h K).equivFun (hallSchurVector K h p)

omit [CharZero K] in
private theorem kernelCoordinates_zero_zero_eq_one (N d : ℕ) :
    kernelCoordinates (0 : K) 0 N d = 1 := by
  classical
  apply polynomialOfMatrix_injective
  rw [polynomialOfMatrix_kernelCoordinates, ← sumAlgEquiv_symm_macdonaldKernel,
    macdonaldKernel_zero_zero_eq_schur]
  simp only [map_sum, map_mul, sumAlgEquiv_symm_map_C, sumAlgEquiv_symm_C_eq_rename]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun μ : d.Partition ↦
    μ.parts.card ≤ Fintype.card (Fin N))]
  have hzero : ∑ μ : {μ : d.Partition // ¬μ.parts.card ≤ Fintype.card (Fin N)},
      rename Sum.inl (schurPoly (Fin N) K μ.1) *
        rename Sum.inr (schurPoly (Fin N) K μ.1) = 0 := by
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    have hh : schurPoly (Fin N) K μ.1 = 0 :=
      (schurPoly_eq_zero_iff μ.1).mpr (by
        rw [YoungDiagram.colLen_zero_ofPartition]
        exact not_le.mp μ.2)
    rw [hh, map_zero, map_zero, zero_mul]
  rw [hzero, add_zero]
  simp only [polynomialOfMatrix, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem powerSumPartNorm_zero_zero {d : ℕ} (p : d.Partition) :
    powerSumPartNorm (0 : K) 0 p = (partitionZ p : K) := by
  rw [powerSumPartNorm_eq_multiplicityFactor_mul,
    show partitionMultiplicityFactor p = partitionZ p from (partitionZ_eq_prod_Icc p).symm]
  have hprod : (p.parts.map (fun r ↦ (1 - (0 : K) ^ r) / (1 - (0 : K) ^ r))).prod = 1 := by
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    simp [zero_pow (p.parts_pos hr).ne']
  rw [hprod, mul_one]

/-- The ordinary Hall pairing is orthonormal on the Schur vectors. -/
theorem hallSchurPowerCoordinates_orthonormal {N d : ℕ} (h : d ≤ N) (p q : d.Partition) :
    ∑ ρ : d.Partition, (partitionZ ρ : K) * hallSchurPowerCoordinates K h p ρ *
      hallSchurPowerCoordinates K h q ρ = if p = q then 1 else 0 := by
  classical
  let i := (unrestrictedPartitions N d h).symm p
  let j := (unrestrictedPartitions N d h).symm q
  let b := schurPolyBasis (Fin N) K d
  have hmat := schurGram_mul_kernelCoordinates
    (isUnit_det_macdonaldGFamily_zero_zero (σ := Fin N) (R := K) (n := d))
  rw [kernelCoordinates_zero_zero_eq_one K, mul_one] at hmat
  have hschur := congrArg (fun M : Matrix (SchurIndex N d) (SchurIndex N d) K ↦ M i j) hmat
  have hpair := macdonaldPairing_eq_weightedPairing_repr N d h (0 : K) 0
    (fun r ↦ by simp) (fun r ↦ by simp)
    isUnit_det_macdonaldGFamily_zero_zero (b i) (b j)
  rw [show (powerSumPartNorm (0 : K) 0 : d.Partition → K) = fun ρ ↦ (partitionZ ρ : K)
    from funext (powerSumPartNorm_zero_zero K)] at hpair
  change macdonaldPairing isUnit_det_macdonaldGFamily_zero_zero (b i) (b j) =
    ∑ ρ : d.Partition, (partitionZ ρ : K) * hallSchurPowerCoordinates K h p ρ *
      hallSchurPowerCoordinates K h q ρ at hpair
  rw [← hpair]
  simpa only [schurGram, Matrix.one_apply, i, j, Equiv.apply_eq_iff_eq, b] using hschur

end QtSelection.Geometry.Character
