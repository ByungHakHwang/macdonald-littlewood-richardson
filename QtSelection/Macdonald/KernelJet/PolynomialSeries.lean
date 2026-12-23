/-
Adapted from PartitionDivisionLean, PartitionDivision/Macdonald/SelfAdjoint.lean,
commit 981fce7d0d86fbf1b27fdddd3d14ed2053b2554f.
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under the Apache License, Version 2.0.
-/
import PartitionDivision.Macdonald.SelfAdjoint

/-!
# The polynomial kernel over a general coefficient ring

The coefficient argument for the kernel uses only the commutative ring operations.
We use that generality to specialize the parameters to the dual numbers.
-/

noncomputable section

namespace QtSelection.Macdonald.KernelJet

open Finset MvPolynomial TauCeti

variable {K : Type*} [CommRing K] {N : ℕ}

/-- **The degree-`d` kernel in `2N` variables**: `Π_d = ∑_λ g_λ(x) m_λ(y)`, with
`xᵢ = X (inl i)` and `yⱼ = X (inr j)`, summed over the partitions `λ` of `d` with at most `N`
parts. -/
noncomputable def kernelPoly (q t : K) (d : ℕ) : MvPolynomial (Fin N ⊕ Fin N) K :=
  ∑ ν : {ν : d.Partition // ν.parts.card ≤ Fintype.card (Fin N)},
    rename Sum.inl (macdonaldGPart (Fin N) q t ν.1) * rename Sum.inr (msymm (Fin N) K ν.1)

/-- The coefficient of `x^r y^c` in `Π_d` is the kernel coefficient when `|r| = |c| = d`. -/
theorem coeff_kernelPoly (q t : K) (d : ℕ) (r c : Fin N →₀ ℕ) :
    (kernelPoly q t d).coeff (Finsupp.sumElim r c) =
      if r.degree = d ∧ c.degree = d then macdonaldKernelCoeff q t ⇑r ⇑c else 0 := by
  rw [← coeff_coeff_macdonaldKernel, macdonaldKernel_eq_sum, kernelPoly]
  simp only [coeff_sum]
  refine sum_congr rfl fun ν _ ↦ ?_
  rw [coeff_sumElim_rename_mul_rename, mul_comm (MvPolynomial.map C _), coeff_C_mul, coeff_map,
    mul_comm (msymm (Fin N) K _), coeff_C_mul]

/-- The factor `f(xᵢ yⱼ u) = ∑ₙ c(n) (xᵢ yⱼ)ⁿ uⁿ` of the kernel, as a power series in `u` over
`K[x, y]`. -/
noncomputable def kernelFactorSeries (q t : K) (i j : Fin N) :
    PowerSeries (MvPolynomial (Fin N ⊕ Fin N) K) :=
  PowerSeries.mk fun n ↦ monomial (n • macdonaldKernelExponent (Fin N) i j) (macdonaldGCoeff q t n)

/-- **The kernel `Π(u) = ∏_{i,j} f(xᵢ yⱼ u)`**, as a power series in `u` over `K[x, y]`. -/
noncomputable def kernelSeries (q t : K) : PowerSeries (MvPolynomial (Fin N ⊕ Fin N) K) :=
  ∏ i, ∏ j, kernelFactorSeries q t i j

/-- **The `u^d`-coefficient of `∏_{i,j} f(xᵢ yⱼ u)` is `Π_d = ∑_λ g_λ(x) m_λ(y)`.** -/
theorem coeff_kernelSeries (q t : K) (d : ℕ) :
    PowerSeries.coeff d (kernelSeries (N := N) q t) = kernelPoly q t d := by
  classical
  ext e
  obtain ⟨⟨r, c⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective e
  have he : Finsupp.sumFinsuppEquivProdFinsupp.symm (r, c) = Finsupp.sumElim r c := by
    ext (x | x) <;> simp
  rw [he, coeff_kernelPoly, kernelSeries, ← Fintype.prod_prod_type',
    PowerSeries.coeff_prod]
  simp only [kernelFactorSeries, PowerSeries.coeff_mk]
  simp_rw [prod_monomial, coeff_sum, coeff_monomial]
  rw [← sum_filter]
  have hrow (A : Fin N → Fin N → ℕ) (hA : A ∈ contingencyTables ⇑r ⇑c) :
      ∑ p : Fin N × Fin N, A p.1 p.2 = r.degree := by
    rw [mem_contingencyTables] at hA
    rw [Fintype.sum_prod_type, Finsupp.degree_eq_sum]
    exact sum_congr rfl fun i _ ↦ hA.1 i
  have hbij : ∑ l ∈ (univ.finsuppAntidiag d).filter (fun l : Fin N × Fin N →₀ ℕ ↦
        ∑ p ∈ univ, l p • macdonaldKernelExponent (Fin N) p.1 p.2 = Finsupp.sumElim r c),
        ∏ p ∈ univ, macdonaldGCoeff q t (l p) =
      ∑ A ∈ (contingencyTables ⇑r ⇑c).filter (fun A ↦ ∑ p : Fin N × Fin N, A p.1 p.2 = d),
        ∏ i, ∏ j, macdonaldGCoeff q t (A i j) := by
    refine sum_nbij' (fun l i j ↦ l (i, j))
      (fun A ↦ Finsupp.equivFunOnFinite.symm fun p ↦ A p.1 p.2)
      (fun l hl ↦ ?_) (fun A hA ↦ ?_) (fun l _ ↦ ?_) (fun A _ ↦ ?_) fun l _ ↦ ?_
    · simp only [mem_filter, mem_finsuppAntidiag, subset_univ, and_true] at hl
      simp only [mem_filter, mem_contingencyTables]
      refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, hl.1⟩
      · exact (sum_nsmul_macdonaldKernelExponent_inl (fun a b ↦ l (a, b)) i).symm.trans
          (congrArg (· (Sum.inl i)) hl.2)
      · exact (sum_nsmul_macdonaldKernelExponent_inr (fun a b ↦ l (a, b)) j).symm.trans
          (congrArg (· (Sum.inr j)) hl.2)
    · simp only [mem_filter, mem_contingencyTables] at hA
      simp only [mem_filter, mem_finsuppAntidiag, subset_univ, and_true]
      refine ⟨by simpa using hA.2, Finsupp.ext fun s ↦ ?_⟩
      have hs : (∑ p : Fin N × Fin N, (Finsupp.equivFunOnFinite.symm fun p : Fin N × Fin N ↦
          A p.1 p.2) p • macdonaldKernelExponent (Fin N) p.1 p.2) =
          ∑ p : Fin N × Fin N, A p.1 p.2 • macdonaldKernelExponent (Fin N) p.1 p.2 :=
        sum_congr rfl fun p _ ↦ by simp
      rw [hs]
      cases s with
      | inl i => rw [sum_nsmul_macdonaldKernelExponent_inl, Finsupp.sumElim_inl, hA.1.1 i]
      | inr j => rw [sum_nsmul_macdonaldKernelExponent_inr, Finsupp.sumElim_inr, hA.1.2 j]
    · exact Finsupp.ext fun p ↦ by simp
    · funext i j
      simp
    · exact Fintype.prod_prod_type fun p : Fin N × Fin N ↦ macdonaldGCoeff q t (l p)
  rw [hbij]
  by_cases hr : r.degree = d
  · rw [filter_true_of_mem fun A hA ↦ (hrow A hA).trans hr]
    by_cases hc : c.degree = d
    · rw [ite_eq_left ⟨hr, hc⟩, macdonaldKernelCoeff]
    · rw [ite_eq_right fun h ↦ hc h.2]
      refine (macdonaldKernelCoeff_eq_zero_of_sum_ne q t ?_)
      rw [← Finsupp.degree_eq_sum, ← Finsupp.degree_eq_sum, hr]
      exact Ne.symm hc
  · rw [filter_false_of_mem fun A hA h ↦ hr ((hrow A hA).symm.trans h), sum_empty,
      ite_eq_right fun h ↦ hr h.1]

/-- The nested and two-alphabet presentations of the kernel agree. -/
theorem sumAlgEquiv_symm_macdonaldKernel (q t : K) (d : ℕ) :
    (sumAlgEquiv K (Fin N) (Fin N)).symm (macdonaldKernel (Fin N) q t d) =
      kernelPoly (N := N) q t d := by
  rw [macdonaldKernel_eq_sum]
  simp only [map_sum, map_mul, sumAlgEquiv_symm_map_C, sumAlgEquiv_symm_C_eq_rename, kernelPoly]

end QtSelection.Macdonald.KernelJet
