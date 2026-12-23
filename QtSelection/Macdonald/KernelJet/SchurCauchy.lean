import PartitionDivision.Macdonald.Kernel
import PartitionDivision.TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HsymmPart

/-!
# The Schur Cauchy kernel degree by degree

The two Kostka expansions of complete and Schur symmetric polynomials identify the
diagonal kernel of the Macdonald pairing with the Schur Cauchy kernel.
-/

noncomputable section

namespace QtSelection.Macdonald.KernelJet

open MvPolynomial TauCeti Finset

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]

private theorem schurPoly_eq_sum_fitting_msymm {d : ℕ} (μ : d.Partition) :
    schurPoly σ R μ =
      ∑ ν : {ν : d.Partition // ν.parts.card ≤ Fintype.card σ},
        kostkaNumber μ ν.1 • msymm σ R ν.1 := by
  classical
  rw [schurPoly_eq_sum_kostkaNumber_smul_msymm]
  simp only [Nat.cast_smul_eq_nsmul]
  rw [← sum_filter_add_sum_filter_not (univ : Finset d.Partition)
    (p := fun ν ↦ ν.parts.card ≤ Fintype.card σ)]
  have hz : ∑ ν ∈ univ.filter (fun ν : d.Partition ↦ ¬ ν.parts.card ≤ Fintype.card σ),
      kostkaNumber μ ν • msymm σ R ν = 0 := by
    refine sum_eq_zero fun ν hν ↦ ?_
    rw [msymm_eq_zero_of_card_lt R ν (Nat.lt_of_not_ge (mem_filter.mp hν).2), nsmul_zero]
  rw [hz, add_zero]
  exact sum_subtype _ (fun ν ↦ by simp) _

/-- The kernel at the origin is the sum of the tensor squares of Schur polynomials. -/
theorem macdonaldKernel_zero_zero_eq_schur (d : ℕ) :
    macdonaldKernel σ (0 : R) 0 d =
      ∑ μ : d.Partition, map C (schurPoly σ R μ) * C (schurPoly σ R μ) := by
  classical
  rw [macdonaldKernel_eq_sum]
  simp_rw [macdonaldGPart_zero_zero, hsymmPart_eq_sum_kostkaNumber_smul_schurPoly,
    Nat.cast_smul_eq_nsmul, map_sum, map_nsmul, sum_mul, smul_mul_assoc, ← mul_smul_comm,
    ← map_nsmul]
  rw [sum_comm]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [← mul_sum, ← map_sum, ← schurPoly_eq_sum_fitting_msymm]

end QtSelection.Macdonald.KernelJet
