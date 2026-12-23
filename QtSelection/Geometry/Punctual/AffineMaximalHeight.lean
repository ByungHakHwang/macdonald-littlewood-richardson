module

public import QtSelection.Geometry.Punctual.DimensionTrdeg
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Maximal ideal heights in affine domains

The polynomial case follows by adjoining one variable at a time. Noether
normalization transfers the result to affine domains by going down.
-/

@[expose] public noncomputable section

namespace QtSelection.Geometry.Punctual

open scoped Polynomial

/-- The heights of primes are preserved by contraction under an integral
map that satisfies going down. -/
theorem prime_height_eq_of_integral_hasGoingDown (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.IsIntegral A B] [Algebra.HasGoingDown A B] (q : Ideal B)
    [q.IsPrime] : q.height = (q.under A).height := by
  let f := PrimeSpectrum.comap (algebraMap A B)
  have hStrict : StrictMono f := by
    intro a b hab
    change a.asIdeal.under A < b.asIdeal.under A
    exact Ideal.IsIntegral.under_lt_under (R := A) (by exact hab)
  have hDown (a : PrimeSpectrum B) (b : PrimeSpectrum A) (hab : b < f a) :
      ∃ c : PrimeSpectrum B, c < a ∧ f c = b := by
    let : a.asIdeal.LiesOver (f a).asIdeal := ⟨rfl⟩
    obtain ⟨p, hpa, hPrime, hOver⟩ :=
      Ideal.exists_ideal_lt_liesOver_of_lt (p := b.asIdeal) (q := (f a).asIdeal) a.asIdeal hab
    exact ⟨⟨p, hPrime⟩, hpa, PrimeSpectrum.ext (hOver.over).symm⟩
  have h := Order.height_eq_of_strictMono f hStrict hDown (⟨q, inferInstance⟩ : PrimeSpectrum B)
  simp only [← PrimeSpectrum.height_eq_orderHeight] at h
  exact h

/-- Every maximal ideal of an `n`-variable polynomial ring over a field has
height `n`. -/
theorem height_maximal_mvPolynomial_fin (K : Type*) [Field K] (n : ℕ)
    (q : Ideal (MvPolynomial (Fin n) K)) [q.IsMaximal] : q.height = n := by
  induction n with
  | zero =>
    let e := (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).toRingEquiv
    let m := q.map e.toRingHom
    let : m.IsMaximal := Ideal.map_isMaximal_of_equiv e
    have h := Ideal.height_le_ringKrullDim_of_ne_top (I := m) (Ideal.IsMaximal.ne_top inferInstance)
    rw [ringKrullDim_eq_zero_of_field] at h
    have hZero : m.height = 0 := le_antisymm (by exact_mod_cast h) zero_le
    rw [← e.height_map q]
    change m.height = (0 : ℕ)
    exact hZero
  | succ n ih =>
    let R := MvPolynomial (Fin n) K
    let e := (MvPolynomial.finSuccEquiv K n).toRingEquiv
    let m := q.map e.toRingHom
    let : m.IsMaximal := Ideal.map_isMaximal_of_equiv e
    let p := m.under R
    let : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing m
    let : m.LiesOver p := ⟨rfl⟩
    rw [← e.height_map q]
    change m.height = n + 1
    rw [Polynomial.height_eq_height_add_one p m, ih p]

/-- In a finite type domain over a field, every maximal ideal has height
equal to the dimension of the domain. -/
theorem height_maximal_eq_ringKrullDim_of_finiteType (K A : Type*) [Field K] [CommRing A]
    [IsDomain A] [Algebra K A] [Algebra.FiniteType K A] (q : Ideal A) [q.IsMaximal] :
    (q.height : WithBot ℕ∞) = ringKrullDim A := by
  obtain ⟨n, f, hInjective, hIntegral⟩ := exists_integral_inj_algHom_of_fg K A
  let P := MvPolynomial (Fin n) K
  let : Algebra P A := f.toRingHom.toAlgebra
  let : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr hInjective
  let : Algebra.IsIntegral P A := ⟨hIntegral⟩
  let p := q.under P
  let : p.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal q
  have hp : p.height = n := height_maximal_mvPolynomial_fin K n p
  have hq : q.height = p.height := prime_height_eq_of_integral_hasGoingDown P A q
  rw [hq, hp, ringKrullDim_eq_of_integral_algebra P A]
  simp [P]

end QtSelection.Geometry.Punctual
