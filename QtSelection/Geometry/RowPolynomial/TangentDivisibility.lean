module

public import QtSelection.Geometry.RowPolynomial
public import QtSelection.Geometry.MonomialTangent.Readings
public import Mathlib.Algebra.DualNumber

/-!
# Linearizing a divisibility between row polynomials

Monic row products have the same degrees as their reductions. When the
degree inequality from a divisibility is active, the two products are
equal even over the dual numbers. Taking the infinitesimal part of the
second-highest coefficient gives the equality of summed row readings.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace QtSelection.Geometry.RowPolynomials

variable {R : Type*} [CommRing R]

/-- Reduction of a dual number modulo its infinitesimal part. -/
abbrev dualResidue : DualNumber R →+* R :=
  (TrivSqZeroExt.fstHom R R R).toRingHom

/-- The signed infinitesimal coefficient next to the leading one.
The reading of a constant row is zero. -/
def tangentReading (p : Polynomial (DualNumber R)) : R := -p.nextCoeff.snd

theorem tangentReading_of_natDegree_pos {p : Polynomial (DualNumber R)}
    (hp : 0 < p.natDegree) :
    tangentReading p = -(p.coeff (p.natDegree - 1)).snd := by
  rw [tangentReading, Polynomial.nextCoeff_of_natDegree_pos hp]

theorem tangentReading_eq_zero_of_natDegree_zero {p : Polynomial (DualNumber R)}
    (hp : p.natDegree = 0) : tangentReading p = 0 := by
  simp [tangentReading, Polynomial.nextCoeff, hp]

theorem tangentReading_mul {p q : Polynomial (DualNumber R)} (hp : p.Monic) (hq : q.Monic) :
    tangentReading (p * q) = tangentReading p + tangentReading q := by
  rw [tangentReading, hp.nextCoeff_mul hq, TrivSqZeroExt.snd_add, neg_add]
  rfl

theorem tangentReading_prod {ι : Type*} (s : Finset ι)
    (F : ι → Polynomial (DualNumber R)) (hF : ∀ i ∈ s, (F i).Monic) :
    tangentReading (∏ i ∈ s, F i) = ∑ i ∈ s, tangentReading (F i) := by
  simp only [tangentReading, Monic.nextCoeff_prod _ _ hF, TrivSqZeroExt.snd_sum,
    Finset.sum_neg_distrib]

variable {height : ℕ}

/-- The product over a finite selection of row indices. -/
def rowProduct (D : RowPolynomials R height) (s : Finset ℕ) : Polynomial R :=
  ∏ i ∈ s, D.polynomial i

theorem rowProduct_monic (D : RowPolynomials R height) (s : Finset ℕ) :
    (D.rowProduct s).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ ↦ D.monic i

/-- If a monic row reduces to the indicated power of the variable, that
exponent is also the degree over the dual numbers. -/
theorem natDegree_eq_of_reduction [Nontrivial R] {p : Polynomial (DualNumber R)}
    (hp : p.Monic) {m : ℕ} (h : p.map dualResidue = X ^ m) : p.natDegree = m := by
  rw [← hp.natDegree_map (dualResidue (R := R)), h, Polynomial.natDegree_X_pow]

theorem rowProduct_natDegree_of_reduction [Nontrivial R]
    (D : RowPolynomials (DualNumber R) height) (s : Finset ℕ) (d : ℕ → ℕ)
    (hD : ∀ i ∈ s, (D.polynomial i).map dualResidue = X ^ d i) :
    (D.rowProduct s).natDegree = ∑ i ∈ s, d i := by
  rw [rowProduct, Polynomial.natDegree_prod_of_monic s D.polynomial fun i _ ↦ D.monic i]
  exact Finset.sum_congr rfl fun i hi ↦ natDegree_eq_of_reduction (D.monic i) (hD i hi)

section Active

variable [Nontrivial R] {heightL heightM heightN : ℕ}
  {L : RowPolynomials (DualNumber R) heightL} {M : RowPolynomials (DualNumber R) heightM}
  {N : RowPolynomials (DualNumber R) heightN} {I J K : Finset ℕ} {leftDegree rightDegree outputDegree : ℕ → ℕ}
  (hL : ∀ i ∈ I, (L.polynomial i).map dualResidue = X ^ leftDegree i)
  (hM : ∀ j ∈ J, (M.polynomial j).map dualResidue = X ^ rightDegree j)
  (hN : ∀ k ∈ K, (N.polynomial k).map dualResidue = X ^ outputDegree k)
  (hdiv : L.rowProduct I * M.rowProduct J ∣ N.rowProduct K)

include hL hM hN hdiv

/-- A divisibility with equal degrees at the monomial fibre is an equality
of polynomials over the dual numbers. -/
theorem rowProduct_eq_of_active_dvd
    (hactive : (∑ i ∈ I, leftDegree i) + (∑ j ∈ J, rightDegree j) = ∑ k ∈ K, outputDegree k) :
    L.rowProduct I * M.rowProduct J = N.rowProduct K := by
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    ((L.rowProduct_monic I).mul (M.rowProduct_monic J)) (N.rowProduct_monic K) hdiv
  rw [(L.rowProduct_monic I).natDegree_mul (M.rowProduct_monic J),
    L.rowProduct_natDegree_of_reduction I leftDegree hL,
    M.rowProduct_natDegree_of_reduction J rightDegree hM,
    N.rowProduct_natDegree_of_reduction K outputDegree hN, hactive]

/-- The tangent equation of an active row divisibility in the row readings. -/
theorem sum_tangentReadings_eq_of_active_dvd
    (hactive : (∑ i ∈ I, leftDegree i) + (∑ j ∈ J, rightDegree j) = ∑ k ∈ K, outputDegree k) :
    (∑ i ∈ I, tangentReading (L.polynomial i)) +
      (∑ j ∈ J, tangentReading (M.polynomial j)) = ∑ k ∈ K, tangentReading (N.polynomial k) := by
  have h := congrArg tangentReading (rowProduct_eq_of_active_dvd hL hM hN hdiv hactive)
  rw [tangentReading_mul (L.rowProduct_monic I) (M.rowProduct_monic J)] at h
  simpa only [rowProduct, tangentReading_prod _ _ (fun i _ ↦ L.monic i),
    tangentReading_prod _ _ (fun j _ ↦ M.monic j),
    tangentReading_prod _ _ (fun k _ ↦ N.monic k)] using h

end Active

variable [Nontrivial R]

/-- The infinitesimal second-highest coefficients of a row chart at a
monomial diagram vanish on empty rows and agree on equal-length blocks. -/
def cornerReadings {μ : YoungDiagram} (D : RowPolynomials (DualNumber R) height)
    (hD : ∀ i, (D.polynomial i).map dualResidue = X ^ μ.rowLen i) :
    MonomialTangent.readingSubmodule R μ 1 0 := by
  refine ⟨fun i ↦ tangentReading (D.polynomial i), ?_, ?_⟩
  · intro i hi
    simp only [MonomialTangent.Eligible, Nat.add_zero] at hi
    have hz : μ.rowLen i = 0 := by omega
    exact tangentReading_eq_zero_of_natDegree_zero
      ((natDegree_eq_of_reduction (D.monic i) (hD i)).trans hz)
  · intro i hi
    simp only [MonomialTangent.Link, Nat.add_zero] at hi
    have hle := μ.rowLen_anti i (i + 1) (Nat.le_succ i)
    have hlen : μ.rowLen i = μ.rowLen (i + 1) := by omega
    apply congrArg tangentReading
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (D.monic (i + 1)) (D.monic i) (D.adjacent_dvd i)
    rw [natDegree_eq_of_reduction (D.monic i) (hD i),
      natDegree_eq_of_reduction (D.monic (i + 1)) (hD (i + 1)), hlen]

end QtSelection.Geometry.RowPolynomials
