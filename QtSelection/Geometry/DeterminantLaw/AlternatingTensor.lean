import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The alternating line in a tensor power

On the coordinate space with indices `ι → ι`, a vector transforming by the
sign of a permutation of its slots is determined by its entry at the identity
tuple. An operator that preserves this line therefore acts by a scalar.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.DeterminantLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (R : Type*) [CommRing R]

/-- The sign of a finite permutation, with values in the coefficient ring. -/
def permSign (σ : Equiv.Perm ι) : R := ((σ.sign : ℤ) : R)

private theorem permSign_trans (σ τ : Equiv.Perm ι) :
    permSign R (σ.trans τ) = permSign R σ * permSign R τ := by
  simp [permSign, Equiv.Perm.sign_trans, mul_comm]

/-- The alternating tensor of the coordinate basis, normalized at the identity tuple. -/
def alternatingVector (a : ι → ι) : R := by
  classical
  exact if h : Function.Bijective a then permSign R (Equiv.ofBijective a h) else 0

@[simp] theorem alternatingVector_apply_perm (σ : Equiv.Perm ι) :
    alternatingVector R σ = permSign R σ := by
  rw [alternatingVector, dite_eq_left σ.bijective]
  congr 1
  ext i
  rfl

@[simp] theorem alternatingVector_id : alternatingVector R (id : ι → ι) = 1 := by
  exact (alternatingVector_apply_perm R (Equiv.refl ι)).trans (by simp [permSign])

/-- A vector is alternating if precomposing its slot tuple multiplies by the sign. -/
def IsAlternating (v : (ι → ι) → R) : Prop :=
  ∀ (σ : Equiv.Perm ι) (a : ι → ι), v (a ∘ σ) = permSign R σ * v a

theorem alternatingVector_isAlternating : IsAlternating R (alternatingVector R : (ι → ι) → R) := by
  intro σ a
  classical
  by_cases ha : Function.Bijective a
  · have hc : Function.Bijective (a ∘ σ) := ha.comp σ.bijective
    have he : Equiv.ofBijective (a ∘ σ) hc = σ.trans (Equiv.ofBijective a ha) := by
      ext i
      rfl
    simp only [alternatingVector, dite_eq_left ha, dite_eq_left hc, he, permSign_trans]
  · have hc : ¬ Function.Bijective (a ∘ σ) := fun h ↦ ha (by
      simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using
        h.comp σ.symm.bijective)
    simp only [alternatingVector, dite_eq_right ha, dite_eq_right hc, mul_zero]

/-- The orientation tensor has integral entries, so it commutes with change of coefficients. -/
theorem alternatingVector_map {T : Type*} [CommRing T] (f : R →+* T) :
    (alternatingVector T : (ι → ι) → T) = f ∘ alternatingVector R := by
  classical
  funext a
  by_cases ha : Function.Bijective a
  · simp only [Function.comp_apply, alternatingVector, dite_eq_left ha, permSign, map_intCast]
  · simp only [Function.comp_apply, alternatingVector, dite_eq_right ha, map_zero]

private theorem eq_zero_of_eq_neg [Algebra ℚ R] {x : R} (hx : x = -x) : x = 0 := by
  have h2 : (2 : R) * x = 0 := by
    rw [two_mul]
    exact (congrArg (fun y ↦ y + x) hx).trans (neg_add_cancel x)
  have hu : IsUnit (2 : R) := by
    have hq : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa only [map_ofNat] using hq.map (algebraMap ℚ R)
  exact hu.mul_left_cancel (h2.trans (mul_zero _).symm)

/-- Over a rational algebra an alternating vector is its identity entry times the orientation tensor. -/
theorem eq_smul_alternatingVector [Algebra ℚ R] (v : (ι → ι) → R) (hv : IsAlternating R v) :
    v = v id • alternatingVector R := by
  classical
  funext a
  change v a = v id * alternatingVector R a
  by_cases ha : Function.Injective a
  · have hb : Function.Bijective a := ⟨ha, Finite.injective_iff_surjective.mp ha⟩
    let σ : Equiv.Perm ι := Equiv.ofBijective a hb
    have h := hv σ id
    change v a = permSign R σ * v id at h
    rw [h, mul_comm, alternatingVector, dite_eq_left hb]
  · have hb : ¬ Function.Bijective a := fun h ↦ ha h.injective
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp ha
    have hFix : a ∘ Equiv.swap i j = a := by
      funext k
      by_cases hi : k = i
      · subst k
        exact (congrArg a (Equiv.swap_apply_left i j)).trans hij.symm
      by_cases hj : k = j
      · subst k
        exact (congrArg a (Equiv.swap_apply_right i j)).trans hij
      exact congrArg a (Equiv.swap_apply_of_ne_of_ne hi hj)
    have h := hv (Equiv.swap i j) a
    rw [hFix] at h
    have hNeg : v a = -v a := by
      simpa [permSign, Equiv.Perm.sign_swap hne] using h
    simpa only [alternatingVector, dite_eq_right hb, mul_zero] using eq_zero_of_eq_neg R hNeg

private def permTupleEquiv (ι : Type*) :
    Equiv.Perm ι ≃ {a : ι → ι // Function.Bijective a} where
  toFun σ := ⟨σ, σ.bijective⟩
  invFun a := Equiv.ofBijective a.val a.property
  left_inv _ := Equiv.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext rfl

/-- The identity entry of the action of identical matrix factors is the determinant. -/
theorem alternatingVector_det (M : Matrix ι ι R) :
    ∑ a : ι → ι, (∏ i, M i (a i)) * alternatingVector R a = M.det := by
  classical
  let f (a : ι → ι) := (∏ i, M i (a i)) * alternatingVector R a
  have hzero : (∑ a : {a : ι → ι // ¬ Function.Bijective a}, f a) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    simp only [f, alternatingVector, dite_eq_right a.property, mul_zero]
  have hsum := Fintype.sum_subtype_add_sum_subtype Function.Bijective f
  rw [hzero, add_zero] at hsum
  change (∑ a, f a) = M.det
  rw [← hsum, ← Matrix.det_transpose M, Matrix.det_apply']
  symm
  apply Fintype.sum_equiv (permTupleEquiv ι)
  intro σ
  change ((σ.sign : ℤ) : R) * (∏ i, M i (σ i)) =
    (∏ i, M i (σ i)) * alternatingVector R σ
  rw [alternatingVector_apply_perm, permSign, mul_comm]

section ScalarAction

variable [Algebra ℚ R] {S A : Type*} [CommSemiring S] [Semiring A] [Algebra S A] [Algebra S R]

/-- Take the scalar action of an algebra representation on the alternating line. -/
def alternatingScalarHom (f : A →ₐ[S] Matrix (ι → ι) (ι → ι) R)
    (h : ∀ a : A, IsAlternating R (f a *ᵥ alternatingVector R)) : A →ₐ[S] R where
  toFun a := (f a *ᵥ alternatingVector R) id
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by rw [map_add, Matrix.add_mulVec, Pi.add_apply]
  map_mul' a b := by
    let v := alternatingVector R (ι := ι)
    let c := (f b *ᵥ v) id
    have hLine : f b *ᵥ v = c • v := eq_smul_alternatingVector R _ (h b)
    calc
      (f (a * b) *ᵥ v) id = (f a *ᵥ (f b *ᵥ v)) id := by rw [map_mul, Matrix.mulVec_mulVec]
      _ = (f a *ᵥ (c • v)) id := congrArg (fun w ↦ (f a *ᵥ w) id) hLine
      _ = (f a *ᵥ v) id * c := by rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  commutes' s := by
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, alternatingVector_id, Algebra.smul_def, mul_one]

end ScalarAction

end QtSelection.Geometry.DeterminantLaw
