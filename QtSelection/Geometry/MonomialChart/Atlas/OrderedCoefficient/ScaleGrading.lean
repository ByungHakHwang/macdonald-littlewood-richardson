import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Scaling
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Stable ideals for the coordinate torus are bihomogeneous

An infinite field supplies enough evaluation points to recover every
bihomogeneous component from coordinate scalings.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open MvPolynomial

universe u

/-- An ordered horizontal variable has degree `(1, 0)`, and a vertical
variable has degree `(0, 1)`. -/
def orderedVariableBidegree {n : ℕ} (i : OrderedLabel.{u} n × Bool) : ℕ × ℕ :=
  if i.2 then (0, 1) else (1, 0)

theorem orderedMonomialBidegree {n : ℕ} (d : (OrderedLabel.{u} n × Bool) →₀ ℕ) :
    Finsupp.weight orderedVariableBidegree d =
      (d.sum (fun i k ↦ if i.2 then 0 else k), d.sum (fun i k ↦ if i.2 then k else 0)) := by
  rw [Finsupp.weight_apply]
  apply Prod.ext
  · simp only [Finsupp.sum, Prod.fst_sum]
    apply Finset.sum_congr rfl
    rintro ⟨i, b⟩ _
    cases b <;> simp [orderedVariableBidegree]
  · simp only [Finsupp.sum, Prod.snd_sum]
    apply Finset.sum_congr rfl
    rintro ⟨i, b⟩ _
    cases b <;> simp [orderedVariableBidegree]

variable {K : Type u} [Field K] {n : ℕ}

local notation "P" => OrderedCoordinateRing K n
local notation "w" => (orderedVariableBidegree (n := n))

private theorem orderedScale_monomial (a b : K)
    (d : (OrderedLabel.{u} n × Bool) →₀ ℕ) (c : K) :
    orderedScale a b n (monomial d c) =
      (a ^ (Finsupp.weight w d).1 * b ^ (Finsupp.weight w d).2) • monomial d c := by
  rw [orderedScale, CycleForm.scaleVariables_monomial, smul_monomial, smul_eq_mul, mul_comm c]
  congr 1
  rw [orderedMonomialBidegree]
  simp only [Finsupp.sum, Finsupp.prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  rintro ⟨i, j⟩ _
  cases j <;> simp

/-- Coordinate scaling acts on each homogeneous component by its bidegree character. -/
theorem orderedScale_apply_of_mem_homogeneous (a b : K) (m : ℕ × ℕ) {p : P}
    (hp : p ∈ weightedHomogeneousSubmodule K w m) :
    orderedScale a b n p = (a ^ m.1 * b ^ m.2) • p := by
  classical
  have h := IsWeightedHomogeneous.weightedHomogeneousComponent_same hp
  rw [← h, weightedHomogeneousComponent_apply, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [orderedScale_monomial, (Finset.mem_filter.mp hd).2]

/-- Relabelling preserves the horizontal and vertical degrees of a polynomial. -/
theorem orderedRelabel_mem_homogeneous (σ : Equiv.Perm (OrderedLabel.{u} n)) (m : ℕ × ℕ) {p : P}
    (hp : p ∈ weightedHomogeneousSubmodule K w m) :
    rename (fun i : OrderedLabel.{u} n × Bool ↦ (σ i.1, i.2)) p ∈
      weightedHomogeneousSubmodule K w m := by
  classical
  have h := IsWeightedHomogeneous.weightedHomogeneousComponent_same hp
  rw [← h, weightedHomogeneousComponent_apply, map_sum]
  apply (weightedHomogeneousSubmodule K w m).sum_mem
  intro d hd
  rw [rename_monomial]
  apply isWeightedHomogeneous_monomial
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index
    (h := fun i : OrderedLabel.{u} n × Bool ↦ fun c : ℕ ↦ c • w i)
    (fun _ ↦ zero_nsmul _) (fun _ i j ↦ add_nsmul _ i j)]
  exact (Finset.mem_filter.mp hd).2

private def bidegreeExponent (m : ℕ × ℕ) : Bool →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j ↦ if j then m.2 else m.1)

private theorem bidegreeExponent_injective : Function.Injective bidegreeExponent := by
  intro a b h
  exact Prod.ext (congrArg (fun d : Bool →₀ ℕ ↦ d false) h) (congrArg (fun d : Bool →₀ ℕ ↦ d true) h)

private theorem prod_bidegreeExponent (t : Bool → K) (m : ℕ × ℕ) :
    (bidegreeExponent m).prod (fun b k ↦ t b ^ k) = t false ^ m.1 * t true ^ m.2 := by
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_bool]
  simp [bidegreeExponent, mul_comm]

private def scalingPolynomial (f : P →ₗ[K] K) (p : P) : MvPolynomial Bool K :=
  ∑ d ∈ p.support, monomial (bidegreeExponent (Finsupp.weight w d)) (f (monomial d (p.coeff d)))

private theorem eval_scalingPolynomial (f : P →ₗ[K] K) (p : P) (t : Bool → K) :
    eval t (scalingPolynomial f p) = f (orderedScale (t false) (t true) n p) := by
  unfold scalingPolynomial
  simp only [map_sum, eval_monomial, prod_bidegreeExponent]
  conv_rhs => rw [p.as_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [orderedScale_monomial, map_smul, smul_eq_mul, mul_comm]

private theorem coeff_scalingPolynomial (f : P →ₗ[K] K) (p : P) (m : ℕ × ℕ) :
    (scalingPolynomial f p).coeff (bidegreeExponent m) =
      f (weightedHomogeneousComponent w m p) := by
  classical
  rw [scalingPolynomial, weightedHomogeneousComponent_apply, map_sum, Finset.sum_filter]
  simp only [coeff_sum, coeff_monomial, bidegreeExponent_injective.eq_iff]

variable [Infinite K]

/-- A polynomial ideal stable under all two-coordinate scalings contains every
bihomogeneous component of each of its elements. -/
theorem orderedBihomogeneousComponent_mem_of_scaleStable (I : Ideal P)
    (hStable : ∀ (a b : Kˣ) (p : P), p ∈ I → orderedScale (a : K) (b : K) n p ∈ I)
    {p : P} (hp : p ∈ I) (m : ℕ × ℕ) :
    weightedHomogeneousComponent w m p ∈ I := by
  classical
  let J : Submodule K P := I.restrictScalars K
  by_contra hm
  obtain ⟨f, hf, hJ⟩ := J.exists_dual_map_eq_bot_of_notMem
    (show weightedHomogeneousComponent w m p ∉ J from hm) inferInstance
  have hvanish (q : P) (hq : q ∈ I) : f q = 0 := by
    have hmem : f q ∈ J.map f := ⟨q, hq, rfl⟩
    simpa only [hJ, Submodule.mem_bot] using hmem
  have hPol : scalingPolynomial f p = 0 := by
    let Q : Set K := ({0} : Set K)ᶜ
    apply MvPolynomial.funext_set (fun _ : Bool ↦ Q)
      (fun _ ↦ (Set.finite_singleton (0 : K)).infinite_compl)
    intro t ht
    have hNZ (i : Bool) : t i ≠ 0 := ht i (Set.mem_univ i)
    rw [eval_scalingPolynomial, map_zero]
    apply hvanish
    exact hStable (Units.mk0 (t false) (hNZ false)) (Units.mk0 (t true) (hNZ true)) p hp
  apply hf
  rw [← coeff_scalingPolynomial, hPol]
  rfl

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The ordinary ordered coordinate bidegree grades every torus-stable ideal. -/
theorem orderedIdeal_isBihomogeneous_of_scaleStable (I : Ideal P)
    (hStable : ∀ (a b : Kˣ) (p : P), p ∈ I → orderedScale (a : K) (b : K) n p ∈ I) :
    I.IsHomogeneous (weightedHomogeneousSubmodule K w) := by
  intro m p hp
  change (((weightedDecomposition K w).decompose' p m : P) ∈ I)
  rw [weightedDecomposition.decompose'_apply]
  exact orderedBihomogeneousComponent_mem_of_scaleStable I hStable hp m

end QtSelection.Geometry.MonomialChart.Atlas
