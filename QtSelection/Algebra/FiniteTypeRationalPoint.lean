import Mathlib.RingTheory.Nullstellensatz

/-!
# Rational points of finite-type affine algebras over an algebraically closed field
-/

namespace QtSelection

variable (K B : Type*) [Field K] [IsAlgClosed K] [CommRing B] [Nontrivial B] [Algebra K B]
variable [Algebra.FiniteType K B]

/-- A nonzero finite-type algebra over an algebraically closed field
has a rational point. -/
theorem nonempty_algHom_of_finiteType_of_isAlgClosed : Nonempty (B →ₐ[K] K) := by
  obtain ⟨m, hm, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal B) bot_ne_top
  let : m.IsMaximal := hm
  let : Field (B ⧸ m) := Ideal.Quotient.field m
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType K B)
  let q := (Ideal.Quotient.mkₐ K m).comp f
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective.comp hf
  have hAlg : Algebra.IsAlgebraic K (B ⧸ m) := by
    rw [Algebra.isAlgebraic_iff_isIntegral, ← algebraMap_isIntegral_iff]
    have h := MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing q.toRingHom hq
    have hEq : q.toRingHom.comp MvPolynomial.C = algebraMap K (B ⧸ m) :=
      RingHom.ext q.commutes
    exact hEq ▸ h
  let e : (B ⧸ m) →ₐ[K] K := IsAlgClosed.lift
  exact ⟨e.comp (Ideal.Quotient.mkₐ K m)⟩

end QtSelection
