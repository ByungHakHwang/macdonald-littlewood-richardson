module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import QtSelection.Macdonald.PowerSumPairing
public import QtSelection.Macdonald.PowerSumPairing.Coefficient
public import QtSelection.Macdonald.PowerSumPairing.TensorModel

/-!
# Power-sum orthogonality in the stable range

The degree-(d) Cauchy kernel diagonalizes the finite Macdonald pairing on
power sums when the alphabet contains at least (d) variables.
-/

@[expose] public section

noncomputable section

open Finset

namespace QtSelection.Macdonald

open MvPolynomial

variable {K : Type*} [Field K] [CharZero K]

/-- The scalar of a partition term in the power-sum expansion of the kernel. -/
def cauchyPartCoeff (q t : K) {d : ℕ} (rho : d.Partition) : K :=
  ∏ r ∈ Finset.Icc 1 d, (PowerSeries.coeff r (generatingExponent q t)) ^ rho.parts.count r *
    algebraMap ℚ K (1 / ((rho.parts.count r).factorial : ℚ))

omit [CharZero K] in
private theorem parts_toFinset_subset_Icc {d : ℕ} (rho : d.Partition) :
    rho.parts.toFinset ⊆ Finset.Icc 1 d := by
  intro r hr
  rw [Multiset.mem_toFinset] at hr
  exact Finset.mem_Icc.mpr ⟨rho.parts_pos hr, rho.le_of_mem_parts hr⟩

/-- Group the product over a partition by multiplicity of its parts. -/
theorem prod_parts_by_multiplicity {M : Type*} [CommMonoid M] {d : ℕ}
    (rho : d.Partition) (f : ℕ → M) :
    (rho.parts.map f).prod = ∏ r ∈ Finset.Icc 1 d, f r ^ rho.parts.count r := by
  rw [Finset.prod_multiset_map_count]
  apply Finset.prod_subset (parts_toFinset_subset_Icc rho)
  intro r _ hr
  rw [Multiset.count_eq_zero_of_notMem (by simpa using hr), pow_zero]

omit [CharZero K] in
private theorem psumPart_eq_prod_powers (N : ℕ) {d : ℕ} (rho : d.Partition) :
    psumPart (Fin N) K rho =
      ∏ r ∈ Finset.Icc 1 d, (psum (Fin N) K r) ^ rho.parts.count r :=
  prod_parts_by_multiplicity rho (psum (Fin N) K)

omit [CharZero K] in
private theorem cauchyExponent_constantCoeff (N : ℕ) (q t : K) :
    PowerSeries.constantCoeff (cauchyExponent N q t) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, cauchyExponent, PowerSeries.coeff_mk,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_generatingExponent]
  simp

/-- The power-sum expansion of the degree-(d) Macdonald kernel. -/
theorem macdonaldKernelPoly_eq_sum_powerSumPart (N d : ℕ) (q t : K)
    (hq : ∀ r : ℕ, 1 - q ^ (r + 1) ≠ 0) :
    macdonaldKernelPoly (N := N) q t d = ∑ rho : d.Partition,
      cauchyPartCoeff q t rho •
        (rename Sum.inl (psumPart (Fin N) K rho) *
          rename Sum.inr (psumPart (Fin N) K rho)) := by
  rw [← coeff_macdonaldKernelU, macdonaldKernelU_eq_powerSumExp N q t hq,
    coeff_seriesExp_eq_sum_partition _ (cauchyExponent_constantCoeff N q t) d]
  refine Finset.sum_congr rfl fun rho _ ↦ ?_
  simp only [cauchyExponent, PowerSeries.coeff_mk, cauchyPartCoeff, psumPart_eq_prod_powers,
    map_prod, map_pow, mul_pow, smul_eq_C_mul]
  have hterm (r : ℕ) :
      (C (PowerSeries.coeff r (generatingExponent q t)) ^ rho.parts.count r *
        rename Sum.inl (psum (Fin N) K r) ^ rho.parts.count r *
        rename Sum.inr (psum (Fin N) K r) ^ rho.parts.count r) *
        (algebraMap ℚ (MvPolynomial (Fin N ⊕ Fin N) K))
          (1 / ((rho.parts.count r).factorial : ℚ)) =
      C ((PowerSeries.coeff r (generatingExponent q t)) ^ rho.parts.count r *
        algebraMap ℚ K (1 / ((rho.parts.count r).factorial : ℚ))) *
          rename Sum.inl (psum (Fin N) K r) ^ rho.parts.count r *
          rename Sum.inr (psum (Fin N) K r) ^ rho.parts.count r := by
    rw [IsScalarTower.algebraMap_eq ℚ K (MvPolynomial (Fin N ⊕ Fin N) K), RingHom.comp_apply,
      algebraMap_eq, map_mul, map_pow]
    ring
  conv_lhs =>
    congr
    · rfl
    · ext r
      rw [hterm]
  simp only [Finset.prod_mul_distrib]
  ring

omit [CharZero K] in
theorem partition_parts_card_le_degree {d : ℕ} (rho : d.Partition) :
    rho.parts.card ≤ d := by
  simpa [rho.parts_sum] using Multiset.card_nsmul_le_sum (a := 1) fun _ hr ↦ rho.parts_pos hr

/-- At least `d` variables suffice to give every partition of `d` a vector. -/
def unrestrictedPartitions (N d : ℕ) (hd : d ≤ N) :
    {rho : d.Partition // rho.parts.card ≤ Fintype.card (Fin N)} ≃ d.Partition where
  toFun := Subtype.val
  invFun := fun rho ↦ ⟨rho, by
    rw [Fintype.card_fin]
    exact (partition_parts_card_le_degree rho).trans hd⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

/-- The squared norm of the power-sum vector indexed by a partition, written with the
multiplicity factors (r^{m_r}m_r!) in the usual symmetric-function convention. -/
def powerSumPartNorm (q t : K) {d : ℕ} (rho : d.Partition) : K :=
  ∏ r ∈ Finset.Icc 1 d, ((r : K) * ((1 - q ^ r) / (1 - t ^ r))) ^ rho.parts.count r *
    ((rho.parts.count r).factorial : K)

/-- The symmetric-function multiplicity factor (z_
ho=\prod_r r^{m_r}m_r!). -/
def partitionMultiplicityFactor {d : ℕ} (rho : d.Partition) : ℕ :=
  ∏ r ∈ Finset.Icc 1 d, r ^ rho.parts.count r * (rho.parts.count r).factorial

omit [CharZero K] in
theorem powerSumPartNorm_eq_multiplicityFactor_mul (q t : K) {d : ℕ} (rho : d.Partition) :
    powerSumPartNorm q t rho =
      (partitionMultiplicityFactor rho : K) *
        (rho.parts.map (fun r ↦ (1 - q ^ r) / (1 - t ^ r))).prod := by
  rw [prod_parts_by_multiplicity, partitionMultiplicityFactor, Nat.cast_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp only [Nat.cast_mul, Nat.cast_pow, mul_pow]
  ring

theorem cauchyPartCoeff_inv_eq_powerSumPartNorm (q t : K) {d : ℕ} (rho : d.Partition) :
    (cauchyPartCoeff q t rho)⁻¹ = powerSumPartNorm q t rho := by
  unfold cauchyPartCoeff powerSumPartNorm
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [generatingExponent, PowerSeries.coeff_mk, map_div₀, map_one, map_natCast]
  have h : (((1 - t ^ r) / (1 - q ^ r)) / (r : K))⁻¹ =
      (r : K) * ((1 - q ^ r) / (1 - t ^ r)) := by
    rw [inv_div, div_div_eq_mul_div, mul_div_assoc]
  rw [mul_inv_rev, inv_div, div_one, ← inv_pow, h, mul_comm]

/-- The finite Macdonald pairing agrees with the usual power-sum diagonal norm on every
homogeneous component whose degree does not exceed the number of variables. -/
theorem macdonaldPairing_powerSumVector_eq (N d : ℕ) (hd : d ≤ N) (q t : K)
    (hq : ∀ r : ℕ, 1 - q ^ (r + 1) ≠ 0)
    (hdet : IsUnit ((TauCeti.msymmBasis (Fin N) K d).det (macdonaldGFamily (Fin N) q t d)))
    (rho tau : d.Partition) :
    macdonaldPairing hdet (powerSumVector N rho) (powerSumVector N tau) =
      if rho = tau then powerSumPartNorm q t rho else 0 := by
  classical
  let e := unrestrictedPartitions N d hd
  have hker := macdonaldKernelPoly_eq_sum_powerSumPart N d q t hq
  rw [← e.sum_comp] at hker
  have h := macdonaldPairing_powerSumVector_eq_of_kernelExpansion N d q t hdet
    (fun r ↦ cauchyPartCoeff q t r.1) hker (e.symm rho) (e.symm tau)
  simpa only [e, unrestrictedPartitions, Equiv.coe_fn_symm_mk, Subtype.mk.injEq,
    cauchyPartCoeff_inv_eq_powerSumPartNorm] using h

/-- When neither parameter is a root of unity, the power-sum norm is nonzero. -/
theorem powerSumPartNorm_ne_zero (q t : K)
    (hq : ∀ r : ℕ, 1 - q ^ (r + 1) ≠ 0) (ht : ∀ r : ℕ, 1 - t ^ (r + 1) ≠ 0)
    {d : ℕ} (rho : d.Partition) : powerSumPartNorm q t rho ≠ 0 := by
  unfold powerSumPartNorm
  apply Finset.prod_ne_zero_iff.mpr
  intro r hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_zero_of_lt (Finset.mem_Icc.mp hr).1)
  exact mul_ne_zero (pow_ne_zero _
    (mul_ne_zero (Nat.cast_ne_zero.mpr k.succ_ne_zero) (div_ne_zero (hq k) (ht k))))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- The power sums indexed by partitions of `d` form a basis in any alphabet of size at least `d`. -/
def powerSumBasis (N d : ℕ) (hd : d ≤ N) (q t : K)
    (hq : ∀ r : ℕ, 1 - q ^ (r + 1) ≠ 0) (ht : ∀ r : ℕ, 1 - t ^ (r + 1) ≠ 0)
    (hdet : IsUnit ((TauCeti.msymmBasis (Fin N) K d).det (macdonaldGFamily (Fin N) q t d))) :
    Module.Basis d.Partition K (TauCeti.symmetricHomogeneousSubmodule (Fin N) K d) := by
  classical
  let _ := Module.Finite.of_basis (TauCeti.msymmBasis (Fin N) K d)
  apply basisOfLinearIndependentOfCardEqFinrank' (powerSumVector N)
  · apply LinearMap.BilinForm.linearIndependent_of_iIsOrtho (B := macdonaldPairing hdet)
    · intro rho tau hne
      change macdonaldPairing hdet (powerSumVector N rho) (powerSumVector N tau) = 0
      rw [macdonaldPairing_powerSumVector_eq N d hd q t hq hdet, ite_eq_right hne]
    · intro rho
      rw [macdonaldPairing_powerSumVector_eq N d hd q t hq hdet, ite_eq_left rfl]
      exact powerSumPartNorm_ne_zero q t hq ht rho
  · exact (Fintype.card_congr (unrestrictedPartitions N d hd)).symm.trans
      (Module.finrank_eq_card_basis (TauCeti.msymmBasis (Fin N) K d)).symm

@[simp]
theorem powerSumBasis_apply (N d : ℕ) (hd : d ≤ N) (q t : K)
    (hq : ∀ r : ℕ, 1 - q ^ (r + 1) ≠ 0) (ht : ∀ r : ℕ, 1 - t ^ (r + 1) ≠ 0)
    (hdet : IsUnit ((TauCeti.msymmBasis (Fin N) K d).det (macdonaldGFamily (Fin N) q t d)))
    (rho : d.Partition) : powerSumBasis N d hd q t hq ht hdet rho = powerSumVector N rho := by
  let _ := Module.Finite.of_basis (TauCeti.msymmBasis (Fin N) K d)
  unfold powerSumBasis
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) rho

end QtSelection.Macdonald
