import QtSelection.Macdonald.KernelJet.Generating
import QtSelection.Macdonald.KernelJet.PolynomialSeries
import QtSelection.Macdonald.KernelJet.SeriesSplit
import QtSelection.Macdonald.StructureDerivative.CoefficientJet

/-!
# The degree-wise first-order Macdonald kernel

Each factor of the diagonal kernel contributes the corresponding power of
one left and one right variable. The product rule sums these contributions
without rebuilding an infinite formal logarithm.
-/

noncomputable section

namespace QtSelection.Macdonald.KernelJet

open Finset MvPolynomial FirstOrder TrivSqZeroExt

abbrev JetPoly (N : ℕ) := MvPolynomial (Fin N ⊕ Fin N) DiagonalField

abbrev qJet : DualNumber DiagonalField := parts RatFunc.X 0
abbrev tJet : DualNumber DiagonalField := parts RatFunc.X RatFunc.X

variable {N : ℕ}

/-- Apply the dual-number coefficient split first to the polynomials and then to the series. -/
def splitKernelSeries :
    PowerSeries (MvPolynomial (Fin N ⊕ Fin N) (DualNumber DiagonalField)) →+*
      DualNumber (PowerSeries (JetPoly N)) :=
  splitDualSeries.comp (PowerSeries.map (splitDualCoefficients (σ := Fin N ⊕ Fin N)))

@[simp]
theorem coeff_splitKernelSeries_fst
    (F : PowerSeries (MvPolynomial (Fin N ⊕ Fin N) (DualNumber DiagonalField))) (d : ℕ) :
    PowerSeries.coeff d (splitKernelSeries F).fst =
      (splitDualCoefficients (PowerSeries.coeff d F)).fst := by
  rw [splitKernelSeries, RingHom.comp_apply, coeff_splitDualSeries_fst,
    PowerSeries.coeff_map]

@[simp]
theorem coeff_splitKernelSeries_snd
    (F : PowerSeries (MvPolynomial (Fin N ⊕ Fin N) (DualNumber DiagonalField))) (d : ℕ) :
    PowerSeries.coeff d (splitKernelSeries F).snd =
      (splitDualCoefficients (PowerSeries.coeff d F)).snd := by
  rw [splitKernelSeries, RingHom.comp_apply, coeff_splitDualSeries_snd,
    PowerSeries.coeff_map]

private theorem splitDualCoefficients_monomial {σ : Type*} (m : σ →₀ ℕ)
    (c : DualNumber DiagonalField) :
    splitDualCoefficients (monomial m c) = parts (monomial m c.fst) (monomial m c.snd) := by
  classical
  apply TrivSqZeroExt.ext
  · apply MvPolynomial.ext
    intro b
    rw [splitDualCoefficients_fst_coeff, parts_fst, coeff_monomial, coeff_monomial]
    split <;> simp
  · apply MvPolynomial.ext
    intro b
    rw [splitDualCoefficients_snd_coeff, parts_snd, coeff_monomial, coeff_monomial]
    split <;> simp

/-- The weight series for the pair of variables indexed by `i` and `j`. -/
def weightFactorSeries (i j : Fin N) : PowerSeries (JetPoly N) :=
  PowerSeries.mk fun n ↦ monomial (n • macdonaldKernelExponent (Fin N) i j) (weight n)

private theorem sum_weight_antidiagonal (n : ℕ) :
    ∑ p ∈ antidiagonal n, weight p.2 = ∑ r ∈ Icc 1 n, weight r := by
  have hswap := Finset.Nat.sum_antidiagonal_swap (n := n) (f := fun p ↦ weight p.1)
  change (∑ p ∈ antidiagonal n, weight p.swap.1) = _
  rw [hswap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h : range (n + 1) = insert 0 (Icc 1 n) := by
    ext r
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [h, sum_insert, weight_zero, zero_add]
  simp

/-- One factor of the kernel is the base factor times one minus its infinitesimal weight. -/
theorem splitKernelFactorSeries_jet (i j : Fin N) :
    splitKernelSeries (kernelFactorSeries qJet tJet i j) =
      parts (kernelFactorSeries (0 : DiagonalField) 0 i j)
        (-(kernelFactorSeries (0 : DiagonalField) 0 i j * weightFactorSeries i j)) := by
  apply TrivSqZeroExt.ext
  · apply PowerSeries.ext
    intro n
    simp only [coeff_splitKernelSeries_fst, kernelFactorSeries, PowerSeries.coeff_mk,
      splitDualCoefficients_monomial, macdonaldGCoeff_jet, parts_fst, macdonaldGCoeff_zero_zero]
  · apply PowerSeries.ext
    intro n
    simp only [coeff_splitKernelSeries_snd, kernelFactorSeries, PowerSeries.coeff_mk,
      splitDualCoefficients_monomial, macdonaldGCoeff_jet, parts_snd]
    simp only [map_neg, PowerSeries.coeff_mul]
    congr 1
    simp only [weightFactorSeries, PowerSeries.coeff_mk,
      macdonaldGCoeff_zero_zero, monomial_mul_monomial, one_mul]
    have hsum :
        ∑ p ∈ antidiagonal n, monomial
          (p.1 • macdonaldKernelExponent (Fin N) i j + p.2 • macdonaldKernelExponent (Fin N) i j)
          (weight p.2) =
        ∑ p ∈ antidiagonal n, monomial (n • macdonaldKernelExponent (Fin N) i j) (weight p.2) := by
      refine sum_congr rfl fun p hp ↦ ?_
      rw [← add_nsmul, mem_antidiagonal.mp hp]
    rw [hsum, ← map_sum, sum_weight_antidiagonal]

private theorem prod_parts_weight {ι A : Type*} [CommRing A] (s : Finset ι) (f w : ι → A) :
    ∏ i ∈ s, parts (f i) (-(f i * w i)) =
      parts (∏ i ∈ s, f i) (-((∏ i ∈ s, f i) * ∑ i ∈ s, w i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      apply TrivSqZeroExt.ext <;> simp
  | @insert x s hx ih =>
      simp only [prod_insert hx, sum_insert hx]
      rw [ih]
      apply TrivSqZeroExt.ext
      · simp only [fst_mul, parts_fst]
      · simp only [DualNumber.snd_mul, parts_snd, parts_fst]
        ring

/-- The derivative of the whole kernel series is the negative weighted base kernel. -/
theorem splitKernelSeries_jet (N : ℕ) :
    splitKernelSeries (kernelSeries (N := N) qJet tJet) =
      parts (kernelSeries (N := N) (0 : DiagonalField) 0)
        (-(kernelSeries (N := N) (0 : DiagonalField) 0 *
          ∑ i : Fin N, ∑ j : Fin N, weightFactorSeries i j)) := by
  simp only [kernelSeries, map_prod, splitKernelFactorSeries_jet]
  simp only [← Fintype.prod_prod_type', ← Fintype.sum_prod_type']
  exact prod_parts_weight univ (fun p : Fin N × Fin N ↦ kernelFactorSeries 0 0 p.1 p.2)
    (fun p ↦ weightFactorSeries p.1 p.2)

/-- The degree-`d` kernel specializes to the degree-`d` base kernel. -/
theorem kernelPoly_jet_fst (N d : ℕ) :
    (splitDualCoefficients (kernelPoly (N := N) qJet tJet d)).fst =
      kernelPoly (N := N) (0 : DiagonalField) 0 d := by
  rw [← coeff_kernelSeries, ← coeff_splitKernelSeries_fst,
    splitKernelSeries_jet, parts_fst, coeff_kernelSeries]

/-- The degree-`d` kernel derivative is the negative sum of the weighted terms obtained
by inserting one power of a left-right variable pair. -/
theorem kernelPoly_jet_snd_antidiagonal (N d : ℕ) :
    (splitDualCoefficients (kernelPoly (N := N) qJet tJet d)).snd =
      -∑ p ∈ antidiagonal d, kernelPoly (N := N) (0 : DiagonalField) 0 p.1 *
        ∑ i : Fin N, ∑ j : Fin N, monomial
          (p.2 • macdonaldKernelExponent (Fin N) i j) (weight p.2) := by
  rw [← coeff_kernelSeries, ← coeff_splitKernelSeries_snd,
    splitKernelSeries_jet, parts_snd, map_neg, PowerSeries.coeff_mul]
  simp only [coeff_kernelSeries, map_sum, weightFactorSeries, PowerSeries.coeff_mk]

end QtSelection.Macdonald.KernelJet
