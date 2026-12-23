import QtSelection.Geometry.HamiltonianFlow.UnionGraphDerivationFlow

/-!
# Analytic flow from a finite-type affine ambient chart
-/

open AlgebraicGeometry CategoryTheory Filter Metric MvPolynomial Set
open scoped Topology

namespace QtSelection.Geometry.HamiltonianFlow

open MonomialChart.Atlas

universe u

private theorem exists_fin_generators_of_noetherian {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) : ∃ (l : ℕ) (p : Fin l → R), Ideal.span (range p) = I := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  let e := Fintype.equivFin (↥s)
  let p := (Subtype.val : s → R) ∘ e.symm
  have hRange : range p = (s : Set R) := by
    rw [show p = Subtype.val ∘ e.symm from rfl, range_comp, e.symm.range_eq_univ, image_univ]
    exact Subtype.range_coe_subtype
  exact ⟨Fintype.card (↥s), p, hRange.symm ▸ hs⟩

private theorem spec_map_rationalPrime {R S : Type} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (f : R →ₐ[ℂ] S) (e : S →ₐ[ℂ] ℂ) :
    Spec.map (CommRingCat.ofHom f.toRingHom) (rationalPrime e) = rationalPrime (e.comp f) := by
  apply PrimeSpectrum.ext
  ext a
  rfl

/-- An ideal-preserving derivation of a finite-type complex affine ambient
chart gives analytic time maps preserving the native smooth locus of the
union graph. A polynomial presentation and finite equation list are obtained
from the finite-type hypothesis. -/
theorem exists_analyticFlow_preserving_unionGraph_smoothLocus_of_finiteTypeChart
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
    {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (L : Ideal R) (d : Derivation ℂ R R) (hStable : ∀ ⦃a⦄, a ∈ L → d a ∈ L)
    (c : Spec (CommRingCat.of (R ⧸ L)) ⟶ globalUnionGraphClosure ℂ hn hm h)
    [IsOpenImmersion c]
    (hc : c ≫ globalUnionGraphClosureToBase ℂ hn hm h = Spec.algebraMap ℂ (R ⧸ L))
    (e : (R ⧸ L) →ₐ[ℂ] ℂ) :
    ∃ (k : ℕ) (ρ : MvPolynomial (Fin k) ℂ →ₐ[ℂ] R), Function.Surjective ρ ∧
      ∃ (q : (MvPolynomial (Fin k) ℂ ⧸ L.comap ρ.toRingHom) ≃ₐ[ℂ] (R ⧸ L)),
        (∀ p, q (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk L (ρ p)) ∧
        ∃ (l : ℕ) (p : Fin l → MvPolynomial (Fin k) ℂ)
          (hp : Ideal.span (range p) = L.comap ρ.toRingHom),
        ∃ D : Derivation ℂ (MvPolynomial (Fin k) ℂ) (MvPolynomial (Fin k) ℂ),
          (∀ f, ρ (D f) = d (ρ f)) ∧
          let x : Fin k → ℂ := fun i ↦ e (Ideal.Quotient.mk L (ρ (X i)))
          let g : (Fin k → ℂ) → Fin l → ℂ := polynomialEquationValues p
          let base := globalUnionGraphClosureToBase ℂ hn hm h
          ∃ (φ : (Fin k → ℂ) × ℝ → (Fin k → ℂ)) (r : ℝ), 0 < r ∧
            ContinuousOn φ (ball x r ×ˢ Ioo (-r) r) ∧
            (∀ t ∈ Ioo (-r) r, AnalyticOnNhd ℂ (fun z ↦ φ (z, t)) (ball x r)) ∧
            (∀ z ∈ ball x r, φ (z, 0) = z ∧ ∀ t ∈ Ioo (-r) r,
              HasDerivAt (fun s ↦ φ (z, s)) (polynomialDerivationVectorField D (φ (z, t))) t ∧
              (g (φ (z, t)) = 0 ↔ g z = 0) ∧ φ (φ (z, t), -t) = z) ∧
            (∀ t ∈ Ioo (-r) r, ∃ hy : g (φ (x, t)) = 0,
              c (rationalPrime ((polynomialRationalPointOfZero p hp (φ (x, t)) hy).comp
                q.symm.toAlgHom)) ∈ base.smoothLocus ↔ c (rationalPrime e) ∈ base.smoothLocus) := by
  obtain ⟨k, ρ, hρ⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := ℂ) (S := R)).mp inferInstance
  let I := L.comap ρ.toRingHom
  let f := (Ideal.Quotient.mkₐ ℂ L).comp ρ
  have hf : Function.Surjective f := (Ideal.Quotient.mkₐ_surjective ℂ L).comp hρ
  have hI : RingHom.ker f.toRingHom = I := by
    ext a
    change Ideal.Quotient.mk L (ρ a) = 0 ↔ ρ a ∈ L
    exact Ideal.Quotient.eq_zero_iff_mem
  let q : (MvPolynomial (Fin k) ℂ ⧸ I) ≃ₐ[ℂ] (R ⧸ L) :=
    (Ideal.quotientEquivAlgOfEq ℂ hI.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hf)
  have hq (a : MvPolynomial (Fin k) ℂ) : q (Ideal.Quotient.mk I a) = Ideal.Quotient.mk L (ρ a) := by
    rfl
  obtain ⟨l, p, hp⟩ := exists_fin_generators_of_noetherian I
  let qSpec := Spec.map q.symm.toRingEquiv.toCommRingCatIso.hom
  let c' := qSpec ≫ c
  have hOpen : IsOpenImmersion c' := inferInstanceAs (IsOpenImmersion (qSpec ≫ c))
  have hc' : c' ≫ globalUnionGraphClosureToBase ℂ hn hm h =
      Spec.algebraMap ℂ (MvPolynomial (Fin k) ℂ ⧸ I) := by
    dsimp only [c']
    rw [Category.assoc, hc]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext z
    exact q.symm.commutes z
  let e' := e.comp q.toAlgHom
  have hX : (fun i ↦ e' (Ideal.Quotient.mk I (X i))) =
      (fun i ↦ e (Ideal.Quotient.mk L (ρ (X i)))) := by
    funext i
    change e (q (Ideal.Quotient.mk I (X i))) = _
    rw [hq]
  have hPoints (a : (MvPolynomial (Fin k) ℂ ⧸ I) →ₐ[ℂ] ℂ) :
      c' (rationalPrime a) = c (rationalPrime (a.comp q.symm.toAlgHom)) := by
    change c (Spec.map (CommRingCat.ofHom q.symm.toAlgHom.toRingHom) (rationalPrime a)) = _
    rw [spec_map_rationalPrime]
  have he : e'.comp q.symm.toAlgHom = e := by
    ext a
    exact congrArg e (q.apply_symm_apply a)
  obtain ⟨D, hD, φ, r, hr, hCont, hReg, hFlow, hSmooth⟩ :=
    exists_analyticFlow_preserving_unionGraph_smoothLocus_of_presentedDerivation hn hm h
      ρ hρ L d hStable (I := I) rfl c' hc' p hp e'
  refine ⟨k, ρ, hρ, q, hq, l, p, hp, D, hD, φ, r, hr, ?_, ?_, ?_, ?_⟩
  · exact hX ▸ hCont
  · exact hX ▸ hReg
  · exact hX ▸ hFlow
  · rw [← hX]
    intro t ht
    obtain ⟨hy, hs⟩ := hSmooth t ht
    rw [hPoints, hPoints, he] at hs
    exact ⟨hy, hs⟩

end QtSelection.Geometry.HamiltonianFlow
