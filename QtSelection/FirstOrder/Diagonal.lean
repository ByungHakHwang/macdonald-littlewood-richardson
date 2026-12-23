import Mathlib.Algebra.MvPolynomial.PDeriv
import QtSelection.FirstOrder.ChangeOfBasis
import QtSelection.FirstOrder.Weights

/-!
# First-order evaluation on the diagonal

The substitution `t = q(1 + ε)`, with `ε² = 0`, is defined on the localization of
the parameter ring at the polynomials nonzero on the diagonal. Its second component
is the logarithmic derivative in the `t` direction. This file proves its product
rule and its values on the fractions that occur in the Macdonald Gram matrix and
hook factors.
-/

namespace QtSelection.FirstOrder

open TrivSqZeroExt

abbrev ParameterPolynomial := MvPolynomial (Fin 2) ℚ
abbrev DiagonalField := RatFunc ℚ

/-- A dual number specified by its constant and first-order coefficients. -/
def parts {K : Type*} (x y : K) : DualNumber K := ⟨x, y⟩

@[simp] theorem parts_fst {K : Type*} (x y : K) : (parts x y).fst = x := rfl
@[simp] theorem parts_snd {K : Type*} (x y : K) : (parts x y).snd = y := rfl

noncomputable section

/-- The substitution `q ↦ (q, 0), t ↦ (q, q)` into the dual numbers. -/
def polynomialJet : ParameterPolynomial →+* DualNumber DiagonalField :=
  MvPolynomial.eval₂Hom (algebraMap ℚ (DualNumber DiagonalField))
    (fun i => if i = 0 then parts RatFunc.X 0 else parts RatFunc.X RatFunc.X)

/-- Diagonal evaluation of a parameter polynomial. -/
def polynomialResidue : ParameterPolynomial →+* DiagonalField :=
  (fstHom DiagonalField DiagonalField DiagonalField).toRingHom.comp polynomialJet

/-- The denominators permitted in a fraction regular at `t = q`. -/
def diagonalDenominators : Submonoid ParameterPolynomial :=
  (nonZeroDivisors DiagonalField).comap polynomialResidue

abbrev DiagonalLocal := Localization diagonalDenominators

theorem mem_diagonalDenominators (p : ParameterPolynomial) :
    p ∈ diagonalDenominators ↔ polynomialResidue p ≠ 0 := by
  exact mem_nonZeroDivisors_iff_ne_zero

private theorem polynomialJet_isUnit (p : diagonalDenominators) :
    IsUnit (polynomialJet p.1) := by
  apply isUnit_iff_isUnit_fst.mpr
  exact isUnit_iff_ne_zero.mpr ((mem_diagonalDenominators p.1).mp p.2)

/-- First-order diagonal evaluation on rational functions regular on the diagonal. -/
def jet : DiagonalLocal →+* DualNumber DiagonalField :=
  IsLocalization.lift (M := diagonalDenominators) polynomialJet_isUnit

/-- Evaluation at `t = q` on the diagonal localization. -/
def residue : DiagonalLocal →+* DiagonalField :=
  (fstHom DiagonalField DiagonalField DiagonalField).toRingHom.comp jet

/-- The coefficient of ε in first-order diagonal evaluation. -/
def differentiate (f : DiagonalLocal) : DiagonalField :=
  (jet f).snd

@[simp]
theorem jet_algebraMap (p : ParameterPolynomial) :
    jet (algebraMap ParameterPolynomial DiagonalLocal p) = polynomialJet p :=
  IsLocalization.lift_eq polynomialJet_isUnit p

theorem jet_fraction (p : ParameterPolynomial) (d : diagonalDenominators) :
    jet (IsLocalization.mk' DiagonalLocal p d) = polynomialJet p * (polynomialJet d.1)⁻¹ := by
  apply (IsLocalization.lift_mk'_spec polynomialJet_isUnit p _ d).mpr
  have hd : (polynomialJet d.1).fst ≠ 0 := (mem_diagonalDenominators d.1).mp d.2
  rw [← mul_assoc, mul_comm (polynomialJet d.1) (polynomialJet p), mul_assoc,
    TrivSqZeroExt.mul_inv_cancel hd, mul_one]

@[simp]
theorem differentiate_add (f g : DiagonalLocal) :
    differentiate (f + g) = differentiate f + differentiate g := by
  simp [differentiate]

private theorem dualNumber_pow_self {K : Type*} [CommRing K] (q : K) (n : ℕ) :
    parts q q ^ n = parts (q ^ n) ((n : K) * q ^ n) := by
  induction n with
  | zero => apply TrivSqZeroExt.ext <;> simp
  | succ n ih =>
      rw [pow_succ (parts q q), ih]
      apply TrivSqZeroExt.ext
      · simp [pow_succ]
      · simp only [DualNumber.snd_mul, parts_fst, parts_snd, Nat.cast_succ, pow_succ]
        ring

@[simp]
theorem polynomialJet_X_zero :
    polynomialJet (MvPolynomial.X 0) = parts RatFunc.X 0 := by
  simp [polynomialJet, MvPolynomial.eval₂Hom_X']

@[simp]
theorem polynomialJet_X_one :
    polynomialJet (MvPolynomial.X 1) = parts RatFunc.X RatFunc.X := by
  norm_num [polynomialJet, MvPolynomial.eval₂Hom_X']

@[simp]
theorem polynomialResidue_X (i : Fin 2) :
    polynomialResidue (MvPolynomial.X i) = RatFunc.X := by
  fin_cases i <;> change (polynomialJet _).fst = _ <;> simp

/-- Diagonal evaluation sends both parameter variables to the same indeterminate. -/
theorem polynomialResidue_eq_eval :
    polynomialResidue =
      MvPolynomial.eval₂Hom (algebraMap ℚ DiagonalField) (fun _ => RatFunc.X) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [polynomialResidue, polynomialJet, MvPolynomial.eval₂Hom_C]
  · intro i
    simp [MvPolynomial.eval₂Hom_X']

/-- The binomial `1 - q^a t^l` in the parameter ring. -/
def binomial (a l : ℕ) : ParameterPolynomial :=
  1 - MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ l

theorem polynomialJet_binomial (a l : ℕ) :
    polynomialJet (binomial a l) =
      parts (1 - RatFunc.X ^ (a + l)) (-(l : DiagonalField) * RatFunc.X ^ (a + l)) := by
  simp only [binomial, map_sub, map_one, map_mul, map_pow, polynomialJet_X_zero,
    polynomialJet_X_one, dualNumber_pow_self]
  change 1 - (inlHom DiagonalField DiagonalField RatFunc.X) ^ a *
      parts ((RatFunc.X : DiagonalField) ^ l) ((l : DiagonalField) * RatFunc.X ^ l) = _
  rw [← map_pow]
  apply TrivSqZeroExt.ext
  · simp [pow_add]
  · simp only [snd_sub, snd_one, DualNumber.snd_mul, inlHom_apply, fst_inl, snd_inl,
      zero_mul, add_zero, zero_sub, pow_add, parts_fst, parts_snd]
    ring

theorem binomial_mem_diagonalDenominators (a l : ℕ) (h : 0 < a + l) :
    binomial a l ∈ diagonalDenominators := by
  rw [mem_diagonalDenominators]
  change (polynomialJet (binomial a l)).fst ≠ _
  rw [polynomialJet_binomial]
  exact one_sub_x_pow_ne_zero _ h

/-- A ratio of binomials regular on the diagonal. -/
def binomialFraction (a l b k : ℕ) (h : 0 < b + k) : DiagonalLocal :=
  IsLocalization.mk' DiagonalLocal (binomial a l) ⟨binomial b k,
    binomial_mem_diagonalDenominators b k h⟩

/-- If the two binomials have the same total degree, the ratio specializes to 1
and its first-order coefficient is the difference of the t-exponents times the
weight `q^n / (1 - q^n)`. -/
theorem jet_binomialFraction (a l b k : ℕ) (heq : a + l = b + k) (h : 0 < b + k) :
    jet (binomialFraction a l b k h) =
      parts 1 (((k : DiagonalField) - (l : DiagonalField)) *
        weight (b + k)) := by
  rw [binomialFraction, jet_fraction, weight]
  dsimp only
  rw [polynomialJet_binomial, polynomialJet_binomial, heq]
  generalize hz : (RatFunc.X : DiagonalField) ^ (b + k) = z
  have hz' : 1 - z ≠ 0 := hz ▸ one_sub_x_pow_ne_zero _ h
  apply TrivSqZeroExt.ext
  · change (1 - z) * (1 - z)⁻¹ = 1
    exact mul_inv_cancel₀ hz'
  · simp only [DualNumber.snd_mul, fst_inv, snd_inv, parts_fst, parts_snd, op_smul_eq_smul,
      smul_eq_mul]
    field_simp [hz']
    ring


theorem jet_hookRatio (a l : ℕ) :
    jet (binomialFraction a (l + 1) (a + 1) l (by omega)) =
      parts 1 (-weight (a + l + 1)) := by
  have h := jet_binomialFraction a (l + 1) (a + 1) l (by omega) (by omega)
  rw [h, show a + 1 + l = a + l + 1 by omega]
  congr 1
  push_cast
  ring

end

end QtSelection.FirstOrder
