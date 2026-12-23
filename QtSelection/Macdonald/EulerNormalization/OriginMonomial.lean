import QtSelection.Hook
import QtSelection.Macdonald

/-!
# Laurent monomials regular at the origin

Clearing denominators in the origin localization gives an equality of
polynomials. Comparing the coefficient at the positive multidegree of a
Laurent monomial detects any negative exponent.
-/

noncomputable section

namespace QtSelection.Macdonald

open MvPolynomial

attribute [local instance] RingHom.ker_isPrime

/-- Rational functions regular at the parameter origin. -/
abbrev OriginLocalRing := Localization.AtPrime (RingHom.ker originSpecialization)

private def parameterDegree (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private theorem parameterMonomial_algebraMap (a b : ℕ) (c : ℚ) :
    algebraMap QTPolynomial QTField (monomial (parameterDegree a b) c) =
      algebraMap ℚ QTField c * (qParameter ^ a * tParameter ^ b) := by
  have h : C c * (qPolynomial ^ a * tPolynomial ^ b) =
      monomial (parameterDegree a b) c := by
    rw [qPolynomial, tPolynomial, X_pow_eq_monomial, X_pow_eq_monomial,
      monomial_mul_monomial, mul_one, ← monomial_zero', monomial_mul_monomial, zero_add, mul_one]
    rfl
  rw [← h, map_mul, map_mul, map_pow, map_pow, qParameter, tParameter]
  congr 1
  exact (IsScalarTower.algebraMap_apply ℚ QTPolynomial QTField c).symm

private theorem zpow_mul_negativePart {a : QTField} (ha : a ≠ 0) (u : ℤ) :
    a ^ u * a ^ (-u).toNat = a ^ u.toNat := by
  rw [← zpow_natCast a (-u).toNat, ← zpow_natCast a u.toNat, ← zpow_add₀ ha]
  congr 1
  omega

/-- A two-parameter Laurent monomial with nonzero scalar can be regular at
the origin only if both of its exponents are nonnegative. -/
theorem nonneg_of_origin_regular_signedLaurentMonomial (x : OriginLocalRing) (s : ℚ)
    (u v : ℤ) (hs : s ≠ 0)
    (hx : algebraMap OriginLocalRing QTField x =
      (algebraMap ℚ QTField s) * qParameter ^ u * tParameter ^ v) : 0 ≤ u ∧ 0 ≤ v := by
  obtain ⟨⟨p, b⟩, rfl⟩ := IsLocalization.mk'_surjective (RingHom.ker originSpecialization).primeCompl x
  let A := algebraMap QTPolynomial QTField
  let pos := parameterDegree u.toNat v.toNat
  let neg := parameterDegree (-u).toNat (-v).toNat
  have hb : constantCoeff (b : QTPolynomial) ≠ 0 := by
    have h := b.property
    rw [Ideal.mem_primeCompl_iff, RingHom.mem_ker] at h
    change (eval₂Hom (RingHom.id ℚ) (fun _ : Fin 2 ↦ 0)) (b : QTPolynomial) ≠ 0 at h
    simpa only [eval₂Hom_zero'_apply, RingHom.id_apply] using h
  have hP := congrArg (algebraMap OriginLocalRing QTField)
    (IsLocalization.mk'_spec OriginLocalRing p b)
  rw [map_mul, hx, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at hP
  have hClear : p * monomial neg 1 = (b : QTPolynomial) * monomial pos s := by
    apply IsFractionRing.injective QTPolynomial QTField
    change A (p * monomial neg 1) = A ((b : QTPolynomial) * monomial pos s)
    dsimp only [neg, pos]
    rw [map_mul, map_mul, parameterMonomial_algebraMap, parameterMonomial_algebraMap,
      map_one, one_mul, ← hP]
    calc
      _ = A (b : QTPolynomial) * ((algebraMap ℚ QTField s) *
          ((qParameter ^ u * qParameter ^ (-u).toNat) *
            (tParameter ^ v * tParameter ^ (-v).toNat))) := by ring
      _ = _ := by
        rw [zpow_mul_negativePart qParameter_ne_zero, zpow_mul_negativePart tParameter_ne_zero]
  have hcoeff := congrArg (fun P : QTPolynomial ↦ P.coeff pos) hClear
  have hRight : ((b : QTPolynomial) * monomial pos s).coeff pos = constantCoeff (b : QTPolynomial) * s := by
    simpa only [zero_add, ← constantCoeff_eq] using coeff_mul_monomial 0 pos s (b : QTPolynomial)
  change (p * monomial neg 1).coeff pos = _ at hcoeff
  rw [coeff_mul_monomial', hRight] at hcoeff
  have hDeg : neg ≤ pos := by
    by_contra h
    have hzero : constantCoeff (b : QTPolynomial) * s = 0 := by
      simpa only [ite_eq_right h] using hcoeff.symm
    exact (mul_ne_zero hb hs) hzero
  have hu := hDeg (0 : Fin 2)
  have hv := hDeg (1 : Fin 2)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := h01.symm
  simp only [neg, pos, parameterDegree, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne h01, Finsupp.single_eq_of_ne h10, Nat.add_zero, Nat.zero_add] at hu hv
  omega

end QtSelection.Macdonald
