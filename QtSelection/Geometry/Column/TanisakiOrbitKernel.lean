import QtSelection.Geometry.Character.CycleAverage
import QtSelection.Macdonald.PowerSumPairing.Orthogonality

/-!
# Complete symmetric functions from orbit coefficients

The ordinary Cauchy kernel has dual complete and monomial presentations.
Extracting the coefficient at a partition monomial in the second alphabet
identifies the power-sum expansion of the corresponding complete product.
-/

noncomputable section

namespace QtSelection.Geometry.Column

open QtSelection.Geometry.Character QtSelection.Macdonald MvPolynomial

variable (K : Type*) [Field K] [CharZero K]

private theorem cauchyPartCoeff_zero_zero {d : ℕ} (ρ : d.Partition) :
    cauchyPartCoeff (0 : K) 0 ρ = (partitionZ ρ : K)⁻¹ := by
  rw [← inv_inv (cauchyPartCoeff (0 : K) 0 ρ), cauchyPartCoeff_inv_eq_powerSumPartNorm,
    powerSumPartNorm_eq_multiplicityFactor_mul]
  have hm : partitionMultiplicityFactor ρ = partitionZ ρ := (partitionZ_eq_prod_Icc ρ).symm
  rw [hm]
  have hprod : (ρ.parts.map (fun r ↦ (1 - (0 : K) ^ r) / (1 - (0 : K) ^ r))).prod = 1 := by
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    simp [zero_pow (ρ.parts_pos hr).ne']
  rw [hprod, mul_one]

/-- The complete product has power-sum coordinates given by the coefficient
at the sorted partition monomial, divided by the cycle centralizer factor. -/
theorem hsymmPart_eq_sum_coeff_partWeight_psumPart {N d : ℕ} (hN : d ≤ N) (μ : d.Partition) :
    hsymmPart (Fin N) K μ =
      ∑ ρ : d.Partition,
        ((partitionZ ρ : K)⁻¹ * (psumPart (Fin N) K ρ).coeff (TauCeti.partWeight (Fin N) μ)) •
          psumPart (Fin N) K ρ := by
  classical
  let e := unrestrictedPartitions N d hN
  let b := e.symm μ
  let c := TauCeti.partWeight (Fin N) μ
  have hμ : μ.parts.card ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    exact (partition_parts_card_le_degree μ).trans hN
  have hb : b.val = μ := e.apply_symm_apply μ
  apply MvPolynomial.ext
  intro r
  have h := congrArg (fun p : MvPolynomial (Fin N ⊕ Fin N) K ↦ p.coeff (Finsupp.sumElim r c))
    (macdonaldKernelPoly_eq_sum_powerSumPart N d (0 : K) 0 (fun i ↦ by simp))
  simp only [macdonaldKernelPoly, coeff_sum, coeff_sumElim_rename_mul_rename, coeff_smul] at h
  have hleft : (∑ ν : {ν : d.Partition // ν.parts.card ≤ Fintype.card (Fin N)},
      (macdonaldGPart (Fin N) (0 : K) 0 ν.val).coeff r * (msymm (Fin N) K ν.val).coeff c) =
      (hsymmPart (Fin N) K μ).coeff r := by
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
    · rw [hb, show c = TauCeti.partWeight (Fin N) μ from rfl,
        TauCeti.coeff_msymm_partWeight K μ μ hμ, ite_eq_left rfl, mul_one, macdonaldGPart_zero_zero]
    · intro ν _ hv
      have hn : μ ≠ ν.val := fun h ↦ hv (Subtype.ext (h.symm.trans hb.symm))
      rw [show c = TauCeti.partWeight (Fin N) μ from rfl,
        TauCeti.coeff_msymm_partWeight K ν.val μ hμ, ite_eq_right hn, mul_zero]
  rw [hleft] at h
  rw [h, coeff_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [coeff_smul, cauchyPartCoeff_zero_zero]
  change (partitionZ ρ : K)⁻¹ * ((psumPart (Fin N) K ρ).coeff r *
    (psumPart (Fin N) K ρ).coeff c) = ((partitionZ ρ : K)⁻¹ *
    (psumPart (Fin N) K ρ).coeff c) * (psumPart (Fin N) K ρ).coeff r
  ring

end QtSelection.Geometry.Column
