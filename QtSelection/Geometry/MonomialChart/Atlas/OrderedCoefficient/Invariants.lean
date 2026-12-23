import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.DistinctSum
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Relabel

/-!
# Generation of ordered-plane invariants from polarized power sums

An unnormalized permutation average of a monomial is a constant times a
sum over injective assignments of its exponent pairs to labels.
Over a rational algebra this permits recovery of every invariant polynomial.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S] {n : ℕ}

private def labelEquiv (n : ℕ) : Fin n ≃ OrderedLabel.{u} n := Equiv.ulift.symm

private def permutationEmbeddingEquiv (n : ℕ) :
    Equiv.Perm (OrderedLabel.{u} n) ≃ (Fin n ↪ OrderedLabel.{u} n) where
  toFun σ := ((labelEquiv.{u} n).trans σ).toEmbedding
  invFun f := Equiv.ofBijective (f ∘ (labelEquiv.{u} n).symm)
    (f.injective.comp (labelEquiv.{u} n).symm.injective).bijective_of_finite
  left_inv σ := Equiv.ext fun i ↦ congrArg σ ((labelEquiv.{u} n).apply_symm_apply i)
  right_inv f := Function.Embedding.ext fun i ↦ congrArg f ((labelEquiv.{u} n).symm_apply_apply i)

private def orderedPermutationSum (f : OrderedCoordinateRing S n) : OrderedCoordinateRing S n :=
  ∑ σ : Equiv.Perm (OrderedLabel.{u} n),
    MvPolynomial.rename (fun i : OrderedLabel.{u} n × Bool ↦ (σ i.1, i.2)) f

private theorem orderedMonomial_eq_prod (d : OrderedLabel.{u} n × Bool →₀ ℕ) (a : S) :
    MvPolynomial.monomial d a = MvPolynomial.C a *
      ∏ i : OrderedLabel.{u} n, labelMonomial S i (d (i, false), d (i, true)) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fintype.prod_prod_type]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp [labelMonomial, mul_comm]

private theorem orderedPermutationSum_monomial
    (d : OrderedLabel.{u} n × Bool →₀ ℕ) (a : S) :
    orderedPermutationSum S (MvPolynomial.monomial d a) = MvPolynomial.C a *
      distinctLabelSum S (n := n) (fun i : Fin n ↦
        (d (labelEquiv.{u} n i, false), d (labelEquiv.{u} n i, true))) := by
  unfold orderedPermutationSum distinctLabelSum
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (permutationEmbeddingEquiv n) _ _ (fun σ ↦ ?_)
  rw [orderedMonomial_eq_prod, map_mul, MvPolynomial.rename_C, map_prod]
  congr 1
  refine (Fintype.prod_equiv (labelEquiv.{u} n) _ _ (fun j ↦ ?_)).symm
  simp [labelMonomial, permutationEmbeddingEquiv]

/-- Every invariant polynomial lies in any subalgebra containing the complete
injection sums of exponent pairs. -/
theorem invariant_mem_of_distinctLabelSums [Algebra ℚ S] (B : Subalgebra S (OrderedCoordinateRing S n))
    (hSums : ∀ a : Fin n → ℕ × ℕ, distinctLabelSum S (n := n) a ∈ B)
    (f : OrderedCoordinateRing S n)
    (hf : ∀ σ : Equiv.Perm (OrderedLabel.{u} n),
      MvPolynomial.rename (fun i : OrderedLabel.{u} n × Bool ↦ (σ i.1, i.2)) f = f) :
    f ∈ B := by
  have hsum : orderedPermutationSum S f ∈ B := by
    clear hf
    induction f using MvPolynomial.induction_on' with
    | monomial d a =>
        rw [orderedPermutationSum_monomial]
        exact B.mul_mem (B.algebraMap_mem a) (hSums _)
    | add f g hF hG =>
        simpa only [orderedPermutationSum, map_add, Finset.sum_add_distrib] using B.add_mem hF hG
  apply mem_subalgebra_of_natCast_mul_mem B
    (Fintype.card_ne_zero (α := Equiv.Perm (OrderedLabel.{u} n)))
  simpa only [orderedPermutationSum, hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum

/-- Over a rational algebra every ordered-plane invariant lies in any subalgebra
containing all polarized power sums. -/
theorem invariant_mem_of_powerSums [Algebra ℚ S] (B : Subalgebra S (OrderedCoordinateRing S n))
    (hB : ∀ a b : ℕ, polarizedPowerSum S n a b ∈ B) (f : OrderedCoordinateRing S n)
    (hf : ∀ σ : Equiv.Perm (OrderedLabel.{u} n),
      MvPolynomial.rename (fun i : OrderedLabel.{u} n × Bool ↦ (σ i.1, i.2)) f = f) :
    f ∈ B :=
  invariant_mem_of_distinctLabelSums S B (distinctLabelSum_mem S B hB) f hf

/-- The subalgebra of polynomials fixed by every permutation of the point labels. -/
def orderedInvariantSubalgebra (n : ℕ) : Subalgebra S (OrderedCoordinateRing S n) where
  carrier := {f | ∀ σ : Equiv.Perm (OrderedLabel.{u} n),
    MvPolynomial.rename (fun i : OrderedLabel.{u} n × Bool ↦ (σ i.1, i.2)) f = f}
  zero_mem' σ := map_zero _
  one_mem' σ := map_one _
  add_mem' hf hg σ := by rw [map_add, hf σ, hg σ]
  mul_mem' hf hg σ := by rw [map_mul, hf σ, hg σ]
  algebraMap_mem' c σ := MvPolynomial.rename_C _ c

/-- Invariance of the ordered cycle map puts every polynomial in its coordinate image
in the invariant subalgebra. -/
theorem orderedCycleCoefficientHom_range_le_invariant (n : ℕ) :
    (orderedCycleCoefficientHom S n).range ≤ orderedInvariantSubalgebra S n := by
  rintro _ ⟨g, rfl⟩ σ
  have h := orderedPointRelabel_comp_orderedCycleMap S σ
  unfold orderedPointRelabel orderedCycleMap at h
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Spec.map_inj] at h
  exact congrArg (fun φ : CommRingCat.of (MvPolynomial (CycleIndex.{u} n) S) ⟶
    CommRingCat.of (OrderedCoordinateRing S n) ↦ φ.hom g) h

end QtSelection.Geometry.MonomialChart.Atlas
