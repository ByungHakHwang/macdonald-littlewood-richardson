import PartitionDivision.TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import PartitionDivision.TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric
import Mathlib.Algebra.Algebra.Rat

/-!
# Schur factors inside an alternating functional
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.RowPolynomial

variable {R A V : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup V] [Module R V] {s : ℕ}

/-- The unnormalized signed sum over permutations of the selected labels. -/
def signedPermutationSum (act : Equiv.Perm (Fin s) → A ≃ₐ[R] A) (a : A) : A :=
  ∑ g : Equiv.Perm (Fin s), (Equiv.Perm.sign g : ℤ) • act g a

private theorem apply_signedPermutationSum (act : Equiv.Perm (Fin s) → A ≃ₐ[R] A)
    (alt : A →ₗ[R] V)
    (hAlt : ∀ g a, alt (act g a) = (Equiv.Perm.sign g : ℤ) • alt a) (a : A) :
    alt (signedPermutationSum act a) = Fintype.card (Equiv.Perm (Fin s)) • alt a := by
  simp only [signedPermutationSum, map_sum, map_zsmul, hAlt, smul_smul,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul, Finset.sum_const, Finset.card_univ]

private theorem signedPermutationSum_mul_fixed (act : Equiv.Perm (Fin s) → A ≃ₐ[R] A)
    (p a : A) (hp : ∀ g, act g p = p) :
    signedPermutationSum act (p * a) = p * signedPermutationSum act a := by
  simp only [signedPermutationSum, map_mul, hp, Finset.mul_sum, mul_smul_comm]

omit [AddCommGroup V] [Module R V] in
private theorem signedPermutationSum_labelPowers (act : Equiv.Perm (Fin s) → A ≃ₐ[R] A)
    (y : Fin s → A) (hy : ∀ g i, act g (y i) = y (g i)) (e : Fin s → ℕ) :
    signedPermutationSum act (∏ i, y i ^ e i) =
      (aeval y) (TauCeti.alternant (Fin s) R e) := by
  rw [TauCeti.alternant_eq_sum]
  simp only [signedPermutationSum, map_sum, map_zsmul, map_prod, map_pow, aeval_X,
    Units.smul_def, hy]

variable [Algebra ℚ R]

private theorem natCard_isUnit (T : Type*) [Fintype T] [Nonempty T] : IsUnit (Fintype.card T : R) := by
  have h : IsUnit (Fintype.card T : ℚ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simpa only [map_natCast] using h.map (algebraMap ℚ R)

/-- Inside any alternating functional, a Schur factor shifts the exponents
of the staircase monomial to the beta numbers. Invariant denominator and
unmarked basis factors can be included in the common multiplier. -/
theorem apply_alternating_schur_times_staircase
    (act : Equiv.Perm (Fin s) → A ≃ₐ[R] A) (alt : A →ₗ[R] V)
    (hAlt : ∀ g a, alt (act g a) = (Equiv.Perm.sign g : ℤ) • alt a)
    (y : Fin s → A) (hy : ∀ g i, act g (y i) = y (g i))
    (p : A) (hp : ∀ g, act g p = p) (shape : YoungDiagram) (hShape : shape.colLen 0 ≤ s) :
    alt ((p * (aeval y) (TauCeti.diagramSchurPoly s R shape)) *
        (∏ i : Fin s, y i ^ (s - 1 - i.val))) =
      alt (p * ∏ i : Fin s, y i ^ shape.betaNumber s i) := by
  let schur := (aeval y) (TauCeti.diagramSchurPoly s R shape)
  have hSchur (g : Equiv.Perm (Fin s)) : act g schur = schur := by
    change (act g).toAlgHom (aeval y (TauCeti.diagramSchurPoly s R shape)) = schur
    have hyPerm : (fun i ↦ (act g).toAlgHom (y i)) = y ∘ g := funext (hy g)
    rw [comp_aeval_apply, hyPerm, ← aeval_rename,
      TauCeti.isSymmetric_diagramSchurPoly s R shape g]
  have hpSchur (g : Equiv.Perm (Fin s)) : act g (p * schur) = p * schur := by
    rw [map_mul, hp, hSchur]
  have hEq :
      signedPermutationSum act ((p * schur) * ∏ i : Fin s, y i ^ (s - 1 - i.val)) =
      signedPermutationSum act (p * ∏ i : Fin s, y i ^ shape.betaNumber s i) := by
    rw [signedPermutationSum_mul_fixed act _ _ hpSchur, signedPermutationSum_mul_fixed act _ _ hp]
    simp only [signedPermutationSum_labelPowers act y hy, mul_assoc, schur]
    rw [← map_mul, TauCeti.diagramSchurPoly_mul_alternant (R := R) s shape hShape]
  apply (IsUnit.smul_left_cancel (natCard_isUnit (R := R) (Equiv.Perm (Fin s)))).mp
  simpa only [Nat.cast_smul_eq_nsmul, apply_signedPermutationSum act alt hAlt] using
    congrArg alt hEq

end QtSelection.Geometry.RowPolynomial
