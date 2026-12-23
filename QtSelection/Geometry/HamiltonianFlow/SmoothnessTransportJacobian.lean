import QtSelection.Geometry.HamiltonianFlow.SmoothnessTransportAlgebra

/-!
# Jacobian minors and smooth local quotients

Selected equations with an invertible minor give a standard smooth open.
The full variety is smooth there if its local dimension is at least the
dimension of this open.
-/

noncomputable section

namespace QtSelection.Geometry.HamiltonianFlow

open _root_.Algebra

universe u w

variable {K : Type u} [Field K] {σ : Type u} {J : Type w}
    [Fintype J] [DecidableEq J]

private def atPrimeEquiv_of_comap {B : Type u} [CommRing B] (s : B)
    (q : Ideal (Localization.Away s)) [q.IsPrime] (p : Ideal B) [p.IsPrime]
    (h : q.comap (algebraMap B (Localization.Away s)) = p) :
    Localization.AtPrime p ≃ₐ[B] Localization.AtPrime q := by
  subst p
  exact IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers s) q

private theorem smooth_localDimension_of_jacobian_nonzero [Finite σ]
    (v : J → MvPolynomial σ K) (a : J ↪ σ)
    (e : (MvPolynomial σ K ⧸ Ideal.span (Set.range v)) →ₐ[K] K)
    (he : (Matrix.of fun i j ↦
      e (Ideal.Quotient.mk _ ((v j).pderiv (a i)))).det ≠ 0) :
    letI : (RingHom.ker e.toRingHom).IsPrime := RingHom.ker_isPrime e.toRingHom
    Algebra.IsSmoothAt K (RingHom.ker e.toRingHom) ∧
      ringKrullDim (Localization.AtPrime (RingHom.ker e.toRingHom)) =
        ((Nat.card σ - Nat.card J : ℕ) : WithBot ℕ∞) := by
  classical
  let B := MvPolynomial σ K ⧸ Ideal.span (Set.range v)
  let P := PreSubmersivePresentation.naive (R := K) (v := v) a a.injective
  let s := P.jacobian
  have hs : e s ≠ 0 := by
    change e P.jacobian ≠ 0
    rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    change e ((Ideal.Quotient.mk _) P.jacobiMatrix.det) ≠ 0
    let f := e.toRingHom.comp (Ideal.Quotient.mk (Ideal.span (Set.range v)))
    change f P.jacobiMatrix.det ≠ 0
    rw [RingHom.map_det]
    convert he using 2
    ext i j
    exact congrArg f (PreSubmersivePresentation.jacobiMatrix_naive a a.injective _ _ i j)
  let C := Localization.Away s
  let Q := PreSubmersivePresentation.localizationAway C s
  let U : SubmersivePresentation K C (Unit ⊕ σ) (Unit ⊕ J) :=
    { toPreSubmersivePresentation := Q.comp P
      jacobian_isUnit := by
        rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
          Algebra.smul_def, PreSubmersivePresentation.localizationAway_jacobian]
        exact (IsLocalization.Away.algebraMap_isUnit s).mul
          (IsLocalization.Away.algebraMap_isUnit s) }
  let : IsStandardSmoothOfRelativeDimension (Nat.card σ - Nat.card J) K C :=
    U.isStandardSmoothOfRelativeDimension (by
      change (Q.comp P).dimension = _
      rw [PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension]
      simp [Presentation.dimension])
  let : IsStandardSmooth K C :=
    IsStandardSmoothOfRelativeDimension.isStandardSmooth (n := Nat.card σ - Nat.card J)
  have hUnit : IsUnit (e s) := isUnit_iff_ne_zero.mpr hs
  let e' : C →ₐ[K] K := IsLocalization.Away.liftAlgHom s hUnit
  let q := RingHom.ker e'.toRingHom
  let : q.IsPrime := RingHom.ker_isPrime e'.toRingHom
  let p := RingHom.ker e.toRingHom
  let : p.IsPrime := RingHom.ker_isPrime e.toRingHom
  have hp : q.comap (algebraMap B C) = p := by
    ext z
    change e' (algebraMap B C z) = 0 ↔ e z = 0
    exact iff_of_eq (congrArg (fun z : K ↦ z = 0)
      (IsLocalization.Away.lift_eq (S := C) (g := e.toRingHom) s hUnit z))
  let equivalence : Localization.AtPrime p ≃ₐ[K] Localization.AtPrime q :=
    (atPrimeEquiv_of_comap s q p hp).restrictScalars K
  exact ⟨Algebra.FormallySmooth.of_equiv equivalence.symm,
    equivalence.toRingEquiv.ringKrullDim.trans
      (ringKrullDim_at_rational_of_standardSmoothDimension e')⟩

/-- A nonvanishing Jacobian minor of equations in the defining ideal proves
smoothness when the local dimension is at least the codimension predicted by
that minor. -/
theorem isSmoothAt_of_jacobian_minor_and_localDimension [Finite σ]
    (I : Ideal (MvPolynomial σ K)) (e : (MvPolynomial σ K ⧸ I) →ₐ[K] K)
    (v : J → MvPolynomial σ K) (a : J ↪ σ) (hv : ∀ j, v j ∈ I)
    (hMinor : (Matrix.of fun i j ↦ e (Ideal.Quotient.mk I ((v j).pderiv (a i)))).det ≠ 0) :
    letI : (RingHom.ker e.toRingHom).IsPrime := RingHom.ker_isPrime e.toRingHom
    ((Nat.card σ - Nat.card J : ℕ) : WithBot ℕ∞) ≤
        ringKrullDim (Localization.AtPrime (RingHom.ker e.toRingHom)) →
      Algebra.IsSmoothAt K (RingHom.ker e.toRingHom) := by
  intro hDim
  let B := MvPolynomial σ K ⧸ Ideal.span (Set.range v)
  have hI : Ideal.span (Set.range v) ≤ I := Ideal.span_le.mpr (Set.range_subset_iff.mpr hv)
  let f : B →ₐ[K] (MvPolynomial σ K ⧸ I) := Ideal.Quotient.factorₐ K hI
  let p := RingHom.ker e.toRingHom
  let : p.IsPrime := RingHom.ker_isPrime e.toRingHom
  let : Algebra.FinitePresentation K B :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range v))
  have h := smooth_localDimension_of_jacobian_nonzero v a (e.comp f) hMinor
  exact isSmoothAt_of_surjective_of_localDimension f (Ideal.Quotient.factor_surjective hI) p
    h.1 h.2.le hDim

end QtSelection.Geometry.HamiltonianFlow
