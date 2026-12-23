import QtSelection.Geometry.Column.CoinvariantDegreeBound
import QtSelection.Geometry.Column.CoinvariantTrace
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# The coinvariant graded trace polynomial

Only finitely many homogeneous pieces of the coinvariant algebra are nonzero.
The power-series trace formula therefore gives a polynomial identity, which
can be evaluated in any field where the cycle denominator is nonzero.
-/

noncomputable section

namespace QtSelection.Geometry.Column

open scoped Polynomial

variable (K : Type*) [Field K] (n : ℕ) (σ : Equiv.Perm (Fin n))

/-- The coinvariant degree piece vanishes above the coordinate exponent bound. -/
theorem coinvariantHomogeneousPiece_eq_bot_of_degree_gt {d : ℕ} (hd : n * (n - 1) < d) :
    coinvariantHomogeneousPiece K n d = ⊥ :=
  coinvariant_homogeneousImage_eq_bot_of_degree_gt K n hd

/-- The graded trace has zero coefficient in every degree above the bound. -/
theorem coeff_coinvariantTraceSeries_eq_zero_of_degree_gt {d : ℕ} (hd : n * (n - 1) < d) :
    PowerSeries.coeff d (coinvariantTraceSeries K n σ) = 0 := by
  rw [coeff_coinvariantTraceSeries]
  have : Subsingleton (coinvariantHomogeneousPiece K n d) := by
    rw [coinvariantHomogeneousPiece_eq_bot_of_degree_gt K n hd]
    infer_instance
  rw [Subsingleton.elim (coinvariantHomogeneousRename K n σ d) 0, map_zero]

/-- The polynomial recording the trace of the given permutation on each degree. -/
def coinvariantTracePolynomial : K[X] :=
  PowerSeries.trunc (n * (n - 1) + 1) (coinvariantTraceSeries K n σ)

@[simp]
theorem coe_coinvariantTracePolynomial :
    (coinvariantTracePolynomial K n σ : PowerSeries K) = coinvariantTraceSeries K n σ := by
  apply PowerSeries.ext
  intro d
  rw [Polynomial.coeff_coe, coinvariantTracePolynomial, PowerSeries.coeff_trunc]
  split_ifs with hd
  · rfl
  · exact (coeff_coinvariantTraceSeries_eq_zero_of_degree_gt K n σ (by omega)).symm

/-- Coefficients of the polynomial are the actual traces of the graded action. -/
@[simp]
theorem coeff_coinvariantTracePolynomial (d : ℕ) :
    (coinvariantTracePolynomial K n σ).coeff d =
      LinearMap.trace K (coinvariantHomogeneousPiece K n d) (coinvariantHomogeneousRename K n σ d) := by
  rw [← Polynomial.coeff_coe, coe_coinvariantTracePolynomial, coeff_coinvariantTraceSeries]

/-- Evaluation sums the traces of the graded action weighted by powers of the parameter. -/
theorem eval_coinvariantTracePolynomial_eq_sum (u : K) :
    (coinvariantTracePolynomial K n σ).eval u =
      ∑ d ∈ Finset.range (n * (n - 1) + 1),
        LinearMap.trace K (coinvariantHomogeneousPiece K n d) (coinvariantHomogeneousRename K n σ d) *
          u ^ d := by
  have hd : (coinvariantTracePolynomial K n σ).natDegree < n * (n - 1) + 1 :=
    PowerSeries.natDegree_trunc_lt _ _
  rw [Polynomial.eval_eq_sum_range' hd]
  simp only [coeff_coinvariantTracePolynomial]

/-- The trace polynomial multiplied by its cycle factors equals the elementary numerator. -/
theorem cycleFactors_mul_coinvariantTracePolynomial :
    (∏ c : PermutationCycle σ, (1 - Polynomial.X ^ permutationCycleLength σ c)) *
      coinvariantTracePolynomial K n σ = ∏ i : Fin n, (1 - Polynomial.X ^ (i.val + 1)) := by
  apply Polynomial.coe_injective K
  change Polynomial.coeToPowerSeries.ringHom (_ * _) = Polynomial.coeToPowerSeries.ringHom _
  simp only [map_mul, map_prod, map_sub, map_one, map_pow,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, coe_coinvariantTracePolynomial]
  exact cycleFactors_mul_coinvariantTraceSeries K n σ

/-- The same polynomial identity using all parts of the permutation partition. -/
theorem partitionFactors_mul_coinvariantTracePolynomial :
    (σ.partition.parts.map (fun m ↦ 1 - Polynomial.X ^ m)).prod *
      coinvariantTracePolynomial K n σ = ∏ i : Fin n, (1 - Polynomial.X ^ (i.val + 1)) := by
  rw [← prod_permutationCycleLength_eq_partition]
  exact cycleFactors_mul_coinvariantTracePolynomial K n σ

/-- Evaluating at a value with nonzero cycle factors gives the character cycle product. -/
theorem eval_coinvariantTracePolynomial_eq_div (u : K)
    (hu : ∀ m ∈ σ.partition.parts, 1 - u ^ m ≠ 0) :
    (coinvariantTracePolynomial K n σ).eval u =
      (∏ i ∈ Finset.range n, (1 - u ^ (i + 1))) /
        (σ.partition.parts.map (fun m ↦ 1 - u ^ m)).prod := by
  have hnz : (σ.partition.parts.map (fun m ↦ 1 - u ^ m)).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro h
    obtain ⟨m, hm, hmzero⟩ := Multiset.mem_map.mp h
    exact hu m hm hmzero
  apply (eq_div_iff hnz).mpr
  rw [mul_comm]
  have h := congrArg (Polynomial.eval u) (partitionFactors_mul_coinvariantTracePolynomial K n σ)
  simp only [Polynomial.eval_mul, Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_apply,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod] at h
  rw [← Fin.prod_univ_eq_prod_range (fun i ↦ 1 - u ^ (i + 1)) n]
  exact h

/-- The cycle product at the inverse parameter, as used in the column specialization. -/
theorem eval_inv_coinvariantTracePolynomial_eq_div (u : K)
    (h : ∀ m ∈ σ.partition.parts, 1 - u ^ m ≠ 0) :
    (coinvariantTracePolynomial K n σ).eval u⁻¹ =
      (∏ i ∈ Finset.range n, (1 - (u⁻¹) ^ (i + 1))) /
        (σ.partition.parts.map (fun m ↦ 1 - (u⁻¹) ^ m)).prod := by
  apply eval_coinvariantTracePolynomial_eq_div K n σ
  intro m hm hz
  rw [inv_pow, sub_eq_zero, one_eq_inv] at hz
  exact h m hm (sub_eq_zero.mpr hz.symm)

end QtSelection.Geometry.Column
