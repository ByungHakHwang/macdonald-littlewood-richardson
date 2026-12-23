import QtSelection.Geometry.AffineFamily.ValuationExtension

/-!
# Extending an affine family with integral coordinates over a valuation ring

The images of the variables in the contracted quotient generate it and are
integral. Thus the quotient is finite, and its embedding in the generic
quotient makes it torsion-free. The valuation-ring argument gives finite
freeness and preserves the rank.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {σ R K : Type*} [Finite σ] [CommRing R] [IsDomain R] [ValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {n : ℕ}

/-- A generic family with integral coordinate images extends by contracting its ideal. -/
theorem exists_valuationExtension_of_isIntegral (F : AffineFamily σ K n)
    (h : ∀ i : σ, IsIntegral R (Ideal.Quotient.mk F.ideal (MvPolynomial.X i))) :
    ∃ F₀ : AffineFamily σ R n,
      F₀.ideal = F.ideal.comap (MvPolynomial.map (algebraMap R K)) ∧
      F₀.baseChange (algebraMap R K) = F := by
  let f := MvPolynomial.map (σ := σ) (algebraMap R K)
  let J := F.ideal.comap f
  let A := MvPolynomial σ R ⧸ J
  let W := MvPolynomial σ K ⧸ F.ideal
  let ι : A →ₐ[R] W :=
    Ideal.quotientMapₐ F.ideal (MvPolynomial.mapAlgHom (Algebra.ofId R K)) le_rfl
  have hι : Function.Injective ι := Ideal.quotientMap_injective
  let x (i : σ) : A := Ideal.Quotient.mk J (MvPolynomial.X i)
  have hx (i : σ) : IsIntegral R (x i) := by
    apply (isIntegral_algHom_iff ι hι).mp
    change IsIntegral R (Ideal.Quotient.mk F.ideal (MvPolynomial.map (algebraMap R K) (MvPolynomial.X i)))
    rw [MvPolynomial.map_X]
    exact h i
  have hxTop : Algebra.adjoin R (Set.range x) = ⊤ := by
    have hEval : MvPolynomial.aeval x = Ideal.Quotient.mkₐ R J := by
      apply MvPolynomial.algHom_ext
      intro i
      exact MvPolynomial.aeval_X x i
    rw [Algebra.adjoin_range_eq_range_aeval, hEval]
    exact (AlgHom.range_eq_top _).mpr (Ideal.Quotient.mkₐ_surjective R J)
  let _ : Module.Finite R A := by
    have hFinite := Algebra.finite_adjoin_of_finite_of_isIntegral (R := R)
      (Set.finite_range x) (by rintro _ ⟨i, rfl⟩; exact hx i)
    rw [hxTop] at hFinite
    let _ : Module.Finite R (⊤ : Subalgebra R A) := hFinite
    exact Module.Finite.of_surjective (Subalgebra.topEquiv (R := R) (A := A)).toLinearMap
      Subalgebra.topEquiv.surjective
  exact exists_valuationExtension_of_finite F ‹_›

/-- Monic polynomial equations over the valuation ring give the integral coordinate condition. -/
theorem exists_valuationExtension_of_monic (F : AffineFamily σ K n)
    (h : ∀ i : σ, ∃ p : Polynomial R, p.Monic ∧
      Polynomial.aeval (Ideal.Quotient.mk F.ideal (MvPolynomial.X i)) p = 0) :
    ∃ F₀ : AffineFamily σ R n,
      F₀.ideal = F.ideal.comap (MvPolynomial.map (algebraMap R K)) ∧
      F₀.baseChange (algebraMap R K) = F := by
  apply exists_valuationExtension_of_isIntegral F
  intro i
  exact h i

/-- It suffices to check the equations after mapping their coefficients to the fraction field. -/
theorem exists_valuationExtension_of_monic_map (F : AffineFamily σ K n)
    (h : ∀ i : σ, ∃ p : Polynomial R, p.Monic ∧
      Polynomial.aeval (Ideal.Quotient.mk F.ideal (MvPolynomial.X i))
        (p.map (algebraMap R K)) = 0) :
    ∃ F₀ : AffineFamily σ R n,
      F₀.ideal = F.ideal.comap (MvPolynomial.map (algebraMap R K)) ∧
      F₀.baseChange (algebraMap R K) = F := by
  apply exists_valuationExtension_of_monic F
  intro i
  obtain ⟨p, hp, hp0⟩ := h i
  exact ⟨p, hp, (Polynomial.aeval_map_algebraMap K _ p).symm.trans hp0⟩

end QtSelection.Geometry.AffineFamily
