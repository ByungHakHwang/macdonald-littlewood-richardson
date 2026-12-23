import QtSelection.Geometry.Column.UnionParameters
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# The dense coprime open of the curvilinear parameter space
-/

noncomputable section

open scoped Polynomial

namespace QtSelection.Geometry.Column

open Polynomial

variable (K : Type*) [Field K] {n m : ℕ}

local notation "R" => CurvilinearUnionRing K n m
local notation "c" => curvilinearUniversalUnion (n := n) (m := m) K

/-- The resultant of the two independent monic input polynomials. -/
def curvilinearUnionResultant : R :=
  (c).firstPolynomial.resultant (c).secondPolynomial

private theorem resultant_monic_map {A B : Type*} [CommRing A] [CommRing B] [Nontrivial B]
    (a : A →+* B) {P Q : A[X]} (hP : P.Monic) (hQ : Q.Monic) :
    (P.map a).resultant (Q.map a) = a (P.resultant Q) := by
  rw [hP.natDegree_map, hQ.natDegree_map, Polynomial.resultant_map_map]

/-- Specialization to powers of `y` and `y-1` proves that the resultant
does not vanish identically. -/
theorem curvilinearUnionResultant_ne_zero : curvilinearUnionResultant (n := n) (m := m) K ≠ 0 := by
  let Q : K[X] := (X - C 1) ^ m
  let a : R →ₐ[K] K := MvPolynomial.aeval (fun
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl i) => Q.coeff i
    | Sum.inr (Sum.inr _) => 0)
  have hP : ((c).firstPolynomial).Monic := curvilinearMonicPolynomial_monic _ _
  have hQ : ((c).secondPolynomial).Monic := curvilinearMonicPolynomial_monic _ _
  have hQ' : Q.Monic := (monic_X_sub_C (1 : K)).pow m
  have hdQ : Q.natDegree = m := by
    change ((X - C (1 : K)) ^ m).natDegree = m
    rw [(monic_X_sub_C (1 : K)).natDegree_pow, natDegree_X_sub_C, mul_one]
  have h₁ : (c).firstPolynomial.map a.toRingHom = X ^ n := by
    simp [CurvilinearUnionCoefficients.firstPolynomial, curvilinearUniversalUnion,
      curvilinearMonicPolynomial, curvilinearPolynomial, Polynomial.map_sum, a]
  have h₂ : (c).secondPolynomial.map a.toRingHom = Q := by
    have h : (c).secondPolynomial.map a.toRingHom =
        curvilinearMonicPolynomial K (fun i : Fin m ↦ Q.coeff i) := by
      simp [CurvilinearUnionCoefficients.secondPolynomial, curvilinearUniversalUnion,
        curvilinearMonicPolynomial, curvilinearPolynomial, Polynomial.map_sum, a]
    rw [h]
    have hSum := hQ'.as_sum
    rw [hdQ] at hSum
    rw [curvilinearMonicPolynomial, curvilinearPolynomial,
      Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ C (Q.coeff i) * X ^ i)]
    exact hSum.symm
  have hc : IsCoprime (X : K[X]) (X - C 1) := by
    refine ⟨1, -1, ?_⟩
    simp
  have hcp : IsCoprime ((X : K[X]) ^ n) Q := hc.pow_left.pow_right
  have hunit : IsUnit (a (curvilinearUnionResultant K (n := n) (m := m))) := by
    have hApply : IsUnit (((c).firstPolynomial.map a.toRingHom).resultant
      ((c).secondPolynomial.map a.toRingHom)) := by
      rw [h₁, h₂]
      exact (isUnit_resultant_iff_isCoprime (monic_X_pow n)).mpr hcp
    exact (resultant_monic_map a.toRingHom hP hQ) ▸ hApply
  intro h
  exact hunit.ne_zero (h ▸ map_zero a)

/-- Over the basic open where the resultant is a unit, the mapped input
polynomials are coprime. -/
theorem curvilinearUnionResultant_coprime_after_map {A : Type*} [CommRing A] [Nontrivial A]
    (a : R →+* A) (ha : IsUnit (a (curvilinearUnionResultant K (n := n) (m := m)))) :
    IsCoprime ((c).firstPolynomial.map a) ((c).secondPolynomial.map a) := by
  have hP : ((c).firstPolynomial).Monic := curvilinearMonicPolynomial_monic _ _
  have hQ : ((c).secondPolynomial).Monic := curvilinearMonicPolynomial_monic _ _
  apply (isUnit_resultant_iff_isCoprime (hP.map a)).mp
  rw [resultant_monic_map a hP hQ]
  exact ha

end QtSelection.Geometry.Column
