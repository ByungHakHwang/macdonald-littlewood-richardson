module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.AdjoinRoot

/-!
# The resolvent in a monic row quotient

The outer indeterminate is `x` and the coefficient ring is `R[u]`.
Monic division constructs the numerator of the inverse of `u - x`.
Its highest coefficient in `x` supplies the diagonal entry in the
row-polynomial calculation of the alternation determinant.
-/

@[expose] public section

noncomputable section

open scoped Polynomial
open Polynomial

namespace QtSelection.Geometry.RowPolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The polynomial (F(u) - F(x)) / (u - x), with `x` the outer variable. -/
def resolventNumerator (F : R[X]) : R[X][X] :=
  F.map Polynomial.C /ₘ (Polynomial.X - Polynomial.C Polynomial.X)

theorem resolventNumerator_spec (F : R[X]) :
    (Polynomial.C Polynomial.X - Polynomial.X) * resolventNumerator F =
      Polynomial.C F - F.map Polynomial.C := by
  have h := Polynomial.modByMonic_add_div (F.map Polynomial.C)
    (Polynomial.X - Polynomial.C Polynomial.X)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, Polynomial.eval_map, Polynomial.eval₂_C_X] at h
  have hq : (Polynomial.X - Polynomial.C Polynomial.X) * resolventNumerator F =
      F.map Polynomial.C - Polynomial.C F := eq_sub_iff_add_eq'.2 h
  rw [← neg_sub (Polynomial.X : R[X][X]) (Polynomial.C Polynomial.X),
    neg_mul (Polynomial.X - Polynomial.C (Polynomial.X : R[X])) (resolventNumerator F),
    hq, neg_sub]

theorem resolventNumerator_natDegree [Nontrivial R] {F : R[X]} (hF : F.Monic) :
    (resolventNumerator F).natDegree = F.natDegree - 1 := by
  rw [resolventNumerator, Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C _),
    hF.natDegree_map, Polynomial.natDegree_X_sub_C]

theorem resolventNumerator_monic [Nontrivial R] {F : R[X]} (hF : F.Monic)
    (hd : 0 < F.natDegree) : (resolventNumerator F).Monic := by
  have h : (Polynomial.X - Polynomial.C (Polynomial.X : R[X])).degree ≤
      (F.map Polynomial.C).degree := by
    rw [Polynomial.degree_X_sub_C, hF.degree_map, Polynomial.degree_eq_natDegree hF.ne_zero]
    exact_mod_cast hd
  rw [Polynomial.Monic, resolventNumerator,
    Polynomial.leadingCoeff_divByMonic_of_monic (Polynomial.monic_X_sub_C _) h]
  exact (hF.map Polynomial.C).leadingCoeff

/-- The coefficient of the last monomial in the row is one before dividing by F(u). -/
theorem resolventNumerator_coeff_last [Nontrivial R] {F : R[X]} (hF : F.Monic)
    (hd : 0 < F.natDegree) : (resolventNumerator F).coeff (F.natDegree - 1) = 1 := by
  rw [← resolventNumerator_natDegree hF, ← Polynomial.leadingCoeff]
  exact (resolventNumerator_monic hF hd).leadingCoeff

theorem resolventNumerator_degree_lt [Nontrivial R] {F : R[X]} (hF : F.Monic)
    (hd : 0 < F.natDegree) : (resolventNumerator F).degree < (F.map Polynomial.C).degree := by
  rw [Polynomial.degree_eq_natDegree (resolventNumerator_monic hF hd).ne_zero,
    resolventNumerator_natDegree hF, hF.degree_map, Polynomial.degree_eq_natDegree hF.ne_zero]
  exact_mod_cast Nat.sub_lt hd Nat.one_pos

/-- The polynomial representing the inverse after making the value of F(u) a unit. -/
def resolvent (F : R[X]) (g : R[X] →+* S) (a : Sˣ) : S[X] :=
  Polynomial.C (↑a⁻¹ : S) * (resolventNumerator F).map g

/-- The displayed inverse evaluates to the inverse of u - x when F(x) = 0. -/
theorem eval_resolvent_mul (F : R[X]) (g : R[X] →+* S) (a : Sˣ) (ha : (a : S) = g F)
    (x : S) (hx : F.eval₂ (g.comp Polynomial.C) x = 0) :
    (g Polynomial.X - x) * (resolvent F g a).eval x = 1 := by
  have h := congrArg (Polynomial.eval₂RingHom g x) (resolventNumerator_spec F)
  simp only [map_mul, map_sub, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    Polynomial.eval₂_X, Polynomial.eval₂_map, hx, sub_zero] at h
  rw [resolvent, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
    mul_left_comm, h, ← ha, Units.inv_mul]

/-- The last row coefficient of the inverse is the inverse of F(u). -/
theorem resolvent_coeff_last [Nontrivial R] {F : R[X]} (hF : F.Monic)
    (hd : 0 < F.natDegree) (g : R[X] →+* S) (a : Sˣ) :
    (resolvent F g a).coeff (F.natDegree - 1) = (↑a⁻¹ : S) := by
  rw [resolvent, Polynomial.coeff_C_mul, Polynomial.coeff_map, resolventNumerator_coeff_last hF hd,
    map_one, mul_one]

theorem resolvent_modByMonic [Nontrivial R] {F : R[X]} (hF : F.Monic)
    (hd : 0 < F.natDegree) (g : R[X] →+* S) (a : Sˣ) :
    resolvent F g a %ₘ (F.map Polynomial.C).map g = resolvent F g a := by
  nontriviality S
  apply (Polynomial.modByMonic_eq_self_iff ((hF.map Polynomial.C).map g)).2
  rw [(hF.map Polynomial.C).degree_map g, resolvent,
    Polynomial.degree_C_mul_of_isUnit a⁻¹.isUnit]
  exact Polynomial.degree_map_le.trans_lt (resolventNumerator_degree_lt hF hd)

end QtSelection.Geometry.RowPolynomial
