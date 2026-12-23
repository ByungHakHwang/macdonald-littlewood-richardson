module

public import Mathlib.Algebra.Polynomial.BigOperators

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Separating polynomial factors at distinct centres

A unit difference of centres is preserved by a nilpotent perturbation.
Consequently a global product identity for the perturbed linear factors
can be restricted to the factors assigned to one centre.
-/

@[expose] public section

open scoped Polynomial

namespace QtSelection.Geometry.Column

open Polynomial

/-- A global factorization with distinct centres restricts to every block of factors
whose roots differ from the centre by nilpotent elements. -/
theorem prod_X_sub_C_filter_eq_pow_of_prod_eq {A σ ι : Type*} [CommRing A]
    [Fintype σ] [Fintype ι] [DecidableEq ι] (assign : σ → ι) (z : ι → A) (y : σ → A)
    (h : ι → ℕ) (hy : ∀ i, IsNilpotent (y i)) (hz : ∀ {j k}, j ≠ k → IsUnit (z j - z k))
    (heq : (∏ i, (X - C (z (assign i) + y i))) = ∏ j, (X - C (z j)) ^ h j) (j : ι) :
    (∏ i ∈ Finset.univ.filter (fun i ↦ assign i = j), (X - C (z j + y i))) = (X - C (z j)) ^ h j := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  let p (i : σ) : A[X] := X - C (z (assign i) + y i)
  let q (k : ι) : A[X] := (X - C (z k)) ^ h k
  let P : A[X] := ∏ i ∈ Finset.univ.filter (fun i ↦ assign i = j), p i
  let P' : A[X] := ∏ i ∈ Finset.univ.filter (fun i ↦ assign i ≠ j), p i
  let Q' : A[X] := ∏ k ∈ Finset.univ.erase j, q k
  have hsplit : P * P' = q j * Q' := calc
    _ = ∏ i, p i := Finset.prod_filter_mul_prod_filter_not _ _ _
    _ = ∏ k, q k := heq
    _ = _ := (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ j)).symm
  have hp : IsCoprime P Q' := by
    apply IsCoprime.prod_right
    intro k hk
    apply IsCoprime.pow_right
    apply IsCoprime.prod_left
    intro i hi
    have ha := (Finset.mem_filter.mp hi).2
    apply isCoprime_X_sub_C_of_isUnit_sub
    rw [ha, add_sub_right_comm]
    exact (hy i).isUnit_add_left_of_commute (hz (Finset.ne_of_mem_erase hk).symm) (Commute.all _ _)
  have hq : IsCoprime (q j) P' := by
    apply IsCoprime.prod_right
    intro i hi
    have ha := (Finset.mem_filter.mp hi).2
    apply IsCoprime.pow_left
    apply isCoprime_X_sub_C_of_isUnit_sub
    rw [sub_add_eq_sub_sub, sub_eq_add_neg (z j - z (assign i))]
    exact (hy i).neg.isUnit_add_left_of_commute (hz ha.symm) (Commute.all _ _)
  have hPdiv : P ∣ q j := hp.dvd_of_dvd_mul_right ⟨P', hsplit.symm⟩
  have hQdiv : q j ∣ P := hq.dvd_of_dvd_mul_right ⟨Q', hsplit⟩
  have hpmonic : P.Monic := monic_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C _)
  have hqmonic : (q j).Monic := (monic_X_sub_C _).pow _
  have hblock : P = q j :=
    eq_of_monic_of_dvd_of_natDegree_le hqmonic hpmonic hQdiv
      (hpmonic.natDegree_le_of_dvd hqmonic.ne_zero hPdiv)
  refine Eq.trans (Finset.prod_congr rfl (fun i hi ↦ ?_) : _ = P) hblock
  simp only [p, (Finset.mem_filter.mp hi).2]

/-- The number of assigned linear factors at each centre is its prescribed multiplicity. -/
theorem card_filter_eq_of_prod_X_sub_C_eq_pow {A σ ι : Type*} [CommRing A] [Nontrivial A]
    [Fintype σ] [Fintype ι] [DecidableEq ι] (assign : σ → ι) (z : ι → A) (y : σ → A)
    (h : ι → ℕ) (hy : ∀ i, IsNilpotent (y i)) (hz : ∀ {j k}, j ≠ k → IsUnit (z j - z k))
    (heq : (∏ i, (X - C (z (assign i) + y i))) = ∏ j, (X - C (z j)) ^ h j) (j : ι) :
    (Finset.univ.filter (fun i ↦ assign i = j)).card = h j := by
  have hd := congrArg natDegree (prod_X_sub_C_filter_eq_pow_of_prod_eq assign z y h hy hz heq j)
  rw [natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C (z j + y i)),
    (monic_X_sub_C (z j)).natDegree_pow] at hd
  simpa only [natDegree_X_sub_C, Finset.sum_const, Nat.nsmul_eq_mul, mul_one] using hd

/-- Translating by the centre gives the characteristic polynomial of the nilpotent coordinates
in each block. -/
theorem prod_X_sub_C_filter_eq_X_pow_of_prod_eq {A σ ι : Type*} [CommRing A]
    [Fintype σ] [Fintype ι] [DecidableEq ι] (assign : σ → ι) (z : ι → A) (y : σ → A)
    (h : ι → ℕ) (hy : ∀ i, IsNilpotent (y i)) (hz : ∀ {j k}, j ≠ k → IsUnit (z j - z k))
    (heq : (∏ i, (X - C (z (assign i) + y i))) = ∏ j, (X - C (z j)) ^ h j) (j : ι) :
    (∏ i ∈ Finset.univ.filter (fun i ↦ assign i = j), (X - C (y i))) = X ^ h j := by
  have hshift (a : A) : (X + C (z j)) - C (z j + a) = X - C a := by
    rw [map_add, add_comm (X : A[X]), add_sub_add_left_eq_sub]
  have hcomp := congrArg (fun p : A[X] ↦ p.comp (X + C (z j)))
    (prod_X_sub_C_filter_eq_pow_of_prod_eq assign z y h hy hz heq j)
  simpa only [prod_comp, pow_comp, sub_comp, X_comp, C_comp, hshift, add_sub_cancel_right] using hcomp

end QtSelection.Geometry.Column
