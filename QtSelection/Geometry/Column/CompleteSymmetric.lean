module

public import QtSelection.Geometry.Column.Coinvariant
public import PartitionDivision.TauCeti.RingTheory.MvPolynomial.Symmetric.Complete
public import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Complete homogeneous functions on subsets of coinvariant variables

The elementary generating polynomial for all labels is one in the coinvariant
quotient. Thus the complete homogeneous series of the selected labels equals
the elementary generating polynomial of the complementary labels.
-/

@[expose] public section

noncomputable section

open scoped Polynomial PowerSeries

namespace QtSelection.Geometry.Column

private def geometricSeries {A : Type*} [CommRing A] (a : A) : PowerSeries A :=
  PowerSeries.mk (fun k ↦ a ^ k)

private theorem geometricSeries_mul_factor {A : Type*} [CommRing A] (a : A) :
    geometricSeries a * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  have h := congrArg (PowerSeries.rescale a) (PowerSeries.mk_one_mul_one_sub_eq_one A)
  simpa [geometricSeries, PowerSeries.rescale_mk, PowerSeries.rescale_X] using h

private theorem map_mk {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (a : ℕ → A) :
    PowerSeries.map f (PowerSeries.mk a) = PowerSeries.mk (fun k ↦ f (a k)) := by
  ext k
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]

private theorem coeff_geometricSeries_prod {K A ι : Type*} [CommRing K] [CommRing A]
    [Algebra K A] [Fintype ι] [DecidableEq ι] (y : ι → A) (k : ℕ) :
    PowerSeries.coeff k (∏ i, geometricSeries (y i)) =
      MvPolynomial.aeval y (MvPolynomial.hsymm ι K k) := by
  have h := congrArg
    ((PowerSeries.map (MvPolynomial.aeval y).toRingHom) :
      PowerSeries (MvPolynomial ι K) →+* PowerSeries A)
    (TauCeti.mk_hsymm_eq_prod_mk_pow (σ := ι) K)
  have h' := congrArg (PowerSeries.coeff k) h
  simpa only [map_prod, map_mk, PowerSeries.coeff_mk, map_pow,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_X, geometricSeries] using h'.symm

private theorem reverse_one {A : Type*} [CommRing A] :
    (1 : Polynomial A).reverse = 1 := by
  simpa only [Polynomial.C_1] using Polynomial.reverse_C (1 : A)

private theorem reverse_X {A : Type*} [CommRing A] :
    (Polynomial.X : Polynomial A).reverse = 1 := by
  simpa only [one_mul, reverse_one] using
    Polynomial.reverse_mul_X (1 : Polynomial A)

private theorem reverse_linear_prod {A ι : Type*} [CommRing A] [Nontrivial A] [DecidableEq ι]
    (y : ι → A) (s : Finset ι) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (y i))).reverse =
      ∏ i ∈ s, (1 - Polynomial.C (y i) * Polynomial.X) := by
  induction s using Finset.induction_on with
  | empty => simp [reverse_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Polynomial.reverse_mul, ih]
    · rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.reverse_add_C]
      simp [sub_eq_add_neg, reverse_X]
    · rw [(Polynomial.monic_X_sub_C (y i)).leadingCoeff,
        (Polynomial.monic_prod_X_sub_C y s).leadingCoeff, one_mul]
      exact one_ne_zero

private theorem elementaryProduct_eq_one (K : Type*) [CommRing K] (n : ℕ) :
    (∏ i, (1 - Polynomial.C (coordinate K n i) * Polynomial.X)) = 1 := by
  nontriviality Coinvariant K n
  rw [← reverse_linear_prod, prod_linear_coordinate,
    ← one_mul ((Polynomial.X : Polynomial (Coinvariant K n)) ^ n),
    Polynomial.reverse_mul_X_pow, reverse_one]

private theorem completeSeries_selected_eq_complement (K : Type*) [CommRing K] (n : ℕ)
    (s : Finset (Fin n)) :
    (∏ i : ↥s, geometricSeries (coordinate K n i.val)) =
      ((∏ i ∈ sᶜ, (1 - Polynomial.C (coordinate K n i) * Polynomial.X) :
        Polynomial (Coinvariant K n)) : PowerSeries (Coinvariant K n)) := by
  let y := coordinate K n
  let g (i : Fin n) : PowerSeries (Coinvariant K n) := geometricSeries (y i)
  let f (i : Fin n) : PowerSeries (Coinvariant K n) := 1 - PowerSeries.C (y i) * PowerSeries.X
  have hcoe (t : Finset (Fin n)) :
      ((∏ i ∈ t, (1 - Polynomial.C (y i) * Polynomial.X) :
        Polynomial (Coinvariant K n)) : PowerSeries (Coinvariant K n)) = ∏ i ∈ t, f i := by
    change Polynomial.coeToPowerSeries.ringHom _ = _
    simp [f]
  rw [hcoe]
  change (∏ i : ↥s, g i.val) = _
  rw [Finset.prod_coe_sort (s := s) (f := g)]
  have hall : (∏ i ∈ s, f i) * (∏ i ∈ sᶜ, f i) = 1 := by
    rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl, ← hcoe,
      elementaryProduct_eq_one, Polynomial.coe_one]
  have hsel : (∏ i ∈ s, g i) * (∏ i ∈ s, f i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    simp [g, f, geometricSeries_mul_factor]
  calc
    (∏ i ∈ s, g i) = (∏ i ∈ s, g i) * 1 := (mul_one _).symm
    _ = (∏ i ∈ s, g i) * ((∏ i ∈ s, f i) * (∏ i ∈ sᶜ, f i)) := by rw [hall]
    _ = ∏ i ∈ sᶜ, f i := by rw [← mul_assoc, hsel, one_mul]

/-- Complete homogeneous functions on the selected coinvariant coordinates
vanish above the number of complementary labels. -/
theorem aeval_hsymm_selected_eq_zero (K : Type*) [CommRing K] (n : ℕ)
    (s : Finset (Fin n)) (k : ℕ) (hk : n - s.card < k) :
    MvPolynomial.aeval (R := K) (fun i : ↥s ↦ coordinate K n i.val)
      (MvPolynomial.hsymm ↥s K k) = 0 := by
  rw [← coeff_geometricSeries_prod, completeSeries_selected_eq_complement, Polynomial.coeff_coe]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  calc
    _ ≤ ∑ i ∈ sᶜ, (1 - Polynomial.C (coordinate K n i) * Polynomial.X).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _i ∈ sᶜ, 1 := by
      apply Finset.sum_le_sum
      intro i _
      refine (Polynomial.natDegree_sub_le_of_le (m := 0) (n := 1) ?_ ?_).trans (by decide)
      · rw [Polynomial.natDegree_one]
      · exact Polynomial.natDegree_mul_le.trans (by simpa using Polynomial.natDegree_X_le)
    _ < k := by simpa [Finset.card_compl] using hk

end QtSelection.Geometry.Column
