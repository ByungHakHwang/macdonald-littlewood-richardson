import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Splitting first-order polynomial coefficients

A polynomial over the dual numbers gives a dual number over the polynomial ring.
The two components are the constant and first-order polynomial coefficients, and
the splitting preserves products, so it can be applied to a product expansion.
-/

namespace QtSelection.DualPolynomial

open MvPolynomial TrivSqZeroExt

/-- Form a dual number from its constant and linear components. -/
def components {K : Type*} (x y : K) : DualNumber K := ⟨x, y⟩

@[simp] theorem components_fst {K : Type*} (x y : K) :
    (components x y).fst = x := rfl

@[simp] theorem components_snd {K : Type*} (x y : K) :
    (components x y).snd = y := rfl

section DualRingHom

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Apply a ring homomorphism to both components of a dual number. -/
def mapDualRingHom (f : R →+* S) : DualNumber R →+* DualNumber S where
  toFun c := components (f c.fst) (f c.snd)
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' x y := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' x y := TrivSqZeroExt.ext (by simp) (by simp)

@[simp] theorem mapDualRingHom_apply (f : R →+* S) (c : DualNumber R) :
    mapDualRingHom f c = components (f c.fst) (f c.snd) := rfl

end DualRingHom

section Polynomial

variable {σ K : Type*} [CommRing K]

/-- Collect first-order polynomial coefficients in a single dual number. -/
noncomputable def splitDualCoefficients : MvPolynomial σ (DualNumber K) →+* DualNumber (MvPolynomial σ K) :=
  eval₂Hom (mapDualRingHom C) (fun i => inl (X i))

@[simp] theorem splitDualCoefficients_C (c : DualNumber K) :
    splitDualCoefficients (σ := σ) (C c) = components (C c.fst) (C c.snd) := by
  rw [splitDualCoefficients, eval₂Hom_C, mapDualRingHom_apply]

@[simp] theorem splitDualCoefficients_X (i : σ) :
    splitDualCoefficients (X i : MvPolynomial σ (DualNumber K)) = inl (X i) := by
  rw [splitDualCoefficients, eval₂Hom_X']

/-- The constant term is coefficientwise specialization of the dual numbers. -/
theorem splitDualCoefficients_fst (p : MvPolynomial σ (DualNumber K)) :
    (splitDualCoefficients p).fst = MvPolynomial.map (fstHom K K K).toRingHom p := by
  have h : (fstHom (MvPolynomial σ K) (MvPolynomial σ K) (MvPolynomial σ K)).toRingHom.comp splitDualCoefficients =
      MvPolynomial.map (fstHom K K K).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp
  exact RingHom.congr_fun h p

/-- The constant component is obtained by projecting each polynomial coefficient. -/
theorem splitDualCoefficients_fst_coeff (p : MvPolynomial σ (DualNumber K)) (d : σ →₀ ℕ) :
    (splitDualCoefficients p).fst.coeff d = (p.coeff d).fst := by
  rw [splitDualCoefficients_fst, coeff_map]
  rfl

/-- The first-order component is obtained by projecting each polynomial coefficient. -/
theorem splitDualCoefficients_snd_coeff (p : MvPolynomial σ (DualNumber K)) (d : σ →₀ ℕ) :
    (splitDualCoefficients p).snd.coeff d = (p.coeff d).snd := by
  classical
  induction p using MvPolynomial.induction_on generalizing d with
  | C c =>
      simp only [splitDualCoefficients_C, components_snd, coeff_C]
      split <;> simp
  | add p q hp hq =>
      simp [hp, hq]
  | mul_X p i hp =>
      rw [map_mul, DualNumber.snd_mul, splitDualCoefficients_X, fst_inl, snd_inl, mul_zero, zero_add]
      rw [coeff_mul_X', coeff_mul_X']
      split <;> simp [hp]

/-- Splitting is compatible with renaming the polynomial variables. -/
theorem splitDualCoefficients_rename {τ : Type*} (f : σ → τ)
    (p : MvPolynomial σ (DualNumber K)) :
    splitDualCoefficients (rename f p) =
      mapDualRingHom (rename f).toRingHom (splitDualCoefficients p) := by
  have h : (splitDualCoefficients (σ := τ) (K := K)).comp
      (rename (R := DualNumber K) f).toRingHom =
      (mapDualRingHom (rename (R := K) f).toRingHom).comp splitDualCoefficients := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [RingHom.comp_apply]
    · intro i
      change splitDualCoefficients (rename f (X i : MvPolynomial σ (DualNumber K))) =
        mapDualRingHom (rename (R := K) f).toRingHom (splitDualCoefficients (X i))
      rw [rename_X, splitDualCoefficients_X, splitDualCoefficients_X, mapDualRingHom_apply]
      apply TrivSqZeroExt.ext <;> simp
  exact RingHom.congr_fun h p

@[simp] theorem splitDualCoefficients_map_inl (p : MvPolynomial σ K) :
    splitDualCoefficients (MvPolynomial.map (inlHom K K) p) = inl p := by
  have h : splitDualCoefficients.comp (MvPolynomial.map (σ := σ) (inlHom K K)) =
      inlHom (MvPolynomial σ K) (MvPolynomial σ K) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, MvPolynomial.map_C, inlHom_apply, splitDualCoefficients_C]
      apply TrivSqZeroExt.ext <;> simp
    · intro i
      rw [RingHom.comp_apply, MvPolynomial.map_X, splitDualCoefficients_X, inlHom_apply]
  exact RingHom.congr_fun h p

theorem splitDualCoefficients_injective :
    Function.Injective (splitDualCoefficients (σ := σ) (K := K)) := by
  intro p q hpq
  apply MvPolynomial.ext
  intro d
  apply TrivSqZeroExt.ext
  · rw [← splitDualCoefficients_fst_coeff, hpq, splitDualCoefficients_fst_coeff]
  · rw [← splitDualCoefficients_snd_coeff, hpq, splitDualCoefficients_snd_coeff]

@[simp] theorem splitDualCoefficients_C_eps_mul_map_inl (p : MvPolynomial σ K) :
    splitDualCoefficients
      (C (DualNumber.eps : DualNumber K) * MvPolynomial.map (inlHom K K) p) = inr p := by
  rw [map_mul, splitDualCoefficients_map_inl, splitDualCoefficients_C]
  apply TrivSqZeroExt.ext <;> simp

theorem splitDualCoefficients_surjective :
    Function.Surjective (splitDualCoefficients (σ := σ) (K := K)) := by
  intro p
  refine ⟨MvPolynomial.map (inlHom K K) p.fst +
    C (DualNumber.eps : DualNumber K) * MvPolynomial.map (inlHom K K) p.snd, ?_⟩
  rw [map_add, splitDualCoefficients_map_inl, splitDualCoefficients_C_eps_mul_map_inl]
  apply TrivSqZeroExt.ext <;> simp

/-- A polynomial over the dual numbers is a dual number over the polynomial ring. -/
noncomputable def polynomialDualEquiv :
    MvPolynomial σ (DualNumber K) ≃+* DualNumber (MvPolynomial σ K) :=
  RingEquiv.ofBijective splitDualCoefficients
    ⟨splitDualCoefficients_injective, splitDualCoefficients_surjective⟩

@[simp] theorem polynomialDualEquiv_apply (p : MvPolynomial σ (DualNumber K)) :
    polynomialDualEquiv p = splitDualCoefficients p := rfl

end Polynomial

end QtSelection.DualPolynomial
