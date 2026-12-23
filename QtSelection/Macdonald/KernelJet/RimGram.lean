import QtSelection.Macdonald.KernelJet
import QtSelection.FirstOrder.Phi

/-!
# The Schur Gram derivative in signed rim-hook coordinates

The first-order term of the degree-wise Cauchy kernel inserts a power sum in
each alphabet. Murnaghan–Nakayama computes the resulting two Schur coordinates.
-/

noncomputable section

namespace QtSelection.Macdonald.KernelJet

open Finset MvPolynomial FirstOrder TauCeti

private theorem psum_mul_schurPoly_rim {σ : Type*} [Fintype σ] {b r : ℕ}
    (hr : 0 < r) (τ : b.Partition) :
    psum σ DiagonalField r * schurPoly σ DiagonalField τ =
      ∑ μ : (b + r).Partition,
        (rimSign r μ τ : DiagonalField) • schurPoly σ DiagonalField μ := by
  have h := powerSum_mul_schur_eq_rimSign (Fintype.card σ) hr τ
  have h' := congrArg (MvPolynomial.map (Int.castRingHom DiagonalField)) h
  have hmap :
      MvPolynomial.map (Int.castRingHom DiagonalField) (psum (Fin (Fintype.card σ)) ℤ r) =
        psum (Fin (Fintype.card σ)) DiagonalField r := by
    simp only [psum, map_sum, map_pow, map_X]
  simp only [map_mul, hmap, map_sum, map_zsmul, map_diagramSchurPoly] at h'
  have h'' := congrArg (rename (Fintype.equivFin σ).symm) h'
  simpa only [map_mul, map_sum, map_zsmul, ← schurPoly_eq_rename, rename_psum,
    Int.cast_smul_eq_zsmul] using h''

private theorem psum_mul_schurPoly_fitting (N : ℕ) {b r : ℕ} (hr : 0 < r) (τ : b.Partition) :
    psum (Fin N) DiagonalField r * schurPoly (Fin N) DiagonalField τ =
      ∑ μ : SchurIndex N (b + r),
        (rimSign r μ.1 τ : DiagonalField) • schurPoly (Fin N) DiagonalField μ.1 := by
  classical
  rw [psum_mul_schurPoly_rim hr, ← Fintype.sum_subtype_add_sum_subtype
      (fun μ : (b + r).Partition ↦ μ.parts.card ≤ Fintype.card (Fin N))]
  suffices (∑ μ : {μ : (b + r).Partition // ¬ μ.parts.card ≤ Fintype.card (Fin N)},
      (rimSign r μ.1 τ : DiagonalField) • schurPoly (Fin N) DiagonalField μ.1) = 0 by
    rw [this, add_zero]
  refine Fintype.sum_eq_zero _ fun μ ↦ ?_
  have h : schurPoly (Fin N) DiagonalField μ.1 = 0 :=
    (schurPoly_eq_zero_iff μ.1).mpr (by
      rw [YoungDiagram.colLen_zero_ofPartition]
      exact not_le.mp μ.2)
  rw [h, smul_zero]

private def powerSumPair (N r : ℕ) : JetPoly N :=
  rename Sum.inl (psum (Fin N) DiagonalField r) *
    rename Sum.inr (psum (Fin N) DiagonalField r)

private theorem weightFactor_sum (N r : ℕ) :
    (∑ i : Fin N, ∑ j : Fin N, monomial
      (r • macdonaldKernelExponent (Fin N) i j) (weight r)) =
        weight r • powerSumPair N r := by
  simp only [powerSumPair, psum, map_sum, map_pow, rename_X, sum_mul, mul_sum, smul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  have hx : (X (Sum.inl i) * X (Sum.inr j) : JetPoly N) =
      monomial (macdonaldKernelExponent (Fin N) i j) 1 := by
    rw [monomial_macdonaldKernelExponent, map_one, one_mul]
  rw [← mul_pow, hx, monomial_pow, one_pow, smul_eq_C_mul, C_mul_monomial, mul_one]

private theorem kernelPoly_jet_snd_powerSum (N d : ℕ) :
    (splitDualCoefficients (kernelPoly (N := N) qJet tJet d)).snd =
      -∑ r ∈ Icc 1 d, weight r •
        (kernelPoly (N := N) (0 : DiagonalField) 0 (d - r) * powerSumPair N r) := by
  rw [kernelPoly_jet_snd_antidiagonal]
  congr 1
  simp only [weightFactor_sum, mul_smul_comm]
  let f : ℕ × ℕ → JetPoly N := fun p ↦
    weight p.1 • (kernelPoly (N := N) (0 : DiagonalField) 0 p.2 * powerSumPair N p.1)
  change (∑ p ∈ antidiagonal d, f p.swap) = _
  rw [Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h : range (d + 1) = insert 0 (Icc 1 d) := by
    ext r
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [h, sum_insert (by simp), show f (0, d - 0) = 0 from by simp [f], zero_add]

private theorem powerSumPair_mul_schurPair (N : ℕ) {b r : ℕ}
    (hr : 0 < r) (τ : b.Partition) :
    (rename Sum.inl (schurPoly (Fin N) DiagonalField τ) *
      rename Sum.inr (schurPoly (Fin N) DiagonalField τ)) * powerSumPair N r =
      polynomialOfMatrix (fun i j : SchurIndex N (b + r) ↦
        ((rimSign r i.1 τ * rimSign r j.1 τ : ℤ) : DiagonalField)) := by
  rw [powerSumPair, mul_mul_mul_comm, ← map_mul, ← map_mul]
  simp_rw [mul_comm (schurPoly (Fin N) DiagonalField τ) (psum (Fin N) DiagonalField r),
    psum_mul_schurPoly_fitting N hr, map_sum, map_smul, sum_mul, mul_sum, smul_mul_assoc,
    mul_smul_comm, smul_smul, Int.cast_mul, polynomialOfMatrix]

private theorem kernelPoly_mul_powerSumPair (N : ℕ) {d r : ℕ} (hr : 0 < r) (hrd : r ≤ d) :
    kernelPoly (N := N) (0 : DiagonalField) 0 (d - r) * powerSumPair N r =
      polynomialOfMatrix (fun i j : SchurIndex N d ↦ (rimGram r i.1 j.1 : DiagonalField)) := by
  have hd : d - r + r = d := Nat.sub_add_cancel hrd
  generalize h : d - r = b at hd ⊢
  subst d
  rw [← sumAlgEquiv_symm_macdonaldKernel, macdonaldKernel_zero_zero_eq_schur]
  simp only [map_sum, map_mul, sumAlgEquiv_symm_map_C, sumAlgEquiv_symm_C_eq_rename]
  rw [sum_mul]
  simp only [powerSumPair_mul_schurPair N hr, polynomialOfMatrix, rimGram]
  rw [h]
  simp only [Int.cast_sum, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  exact Finset.sum_comm (s := (univ : Finset b.Partition))
    (t := (univ : Finset (SchurIndex N (b + r))))

/-- The diagonal logarithmic derivative of the Schur Gram matrix is the weighted rim-hook Gram matrix. -/
theorem gramJet_snd {N d : ℕ} (i j : SchurIndex N d) :
    (gramJet N d i j).snd = ∑ r ∈ Icc 1 d, weight r * (rimGram r i.1 j.1 : DiagonalField) := by
  classical
  let M : Matrix (SchurIndex N d) (SchurIndex N d) DiagonalField :=
    fun i j ↦ ∑ r ∈ Icc 1 d, weight r * (rimGram r i.1 j.1 : DiagonalField)
  have hneg : polynomialOfMatrix (-M) = -polynomialOfMatrix M := by
    simp only [polynomialOfMatrix, Matrix.neg_apply, neg_smul, sum_neg_distrib]
  have hM : matrixSecond (kernelCoordinates qJet tJet N d) = -M := by
    apply polynomialOfMatrix_injective
    rw [← split_polynomialOfMatrix_snd, polynomialOfMatrix_kernelCoordinates,
      kernelPoly_jet_snd_powerSum]
    have h (r : ℕ) (hr : r ∈ Icc 1 d) :=
      kernelPoly_mul_powerSumPair N (mem_Icc.mp hr).1 (mem_Icc.mp hr).2
    rw [sum_congr rfl (fun r hr ↦ congrArg (weight r • ·) (h r hr))]
    rw [hneg]
    apply congrArg Neg.neg
    simp only [polynomialOfMatrix, M, smul_sum, smul_smul]
    simp only [sum_smul]
    rw [Finset.sum_comm (s := Icc 1 d) (t := univ)]
    refine sum_congr rfl fun i _ ↦ ?_
    exact Finset.sum_comm (s := Icc 1 d) (t := (univ : Finset (SchurIndex N d)))
  have h := matrixSecond_gramJet N d
  rw [hM, neg_neg] at h
  exact congrFun (congrFun h i) j

end QtSelection.Macdonald.KernelJet
