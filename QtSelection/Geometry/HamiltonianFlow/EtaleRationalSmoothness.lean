import QtSelection.Geometry.HamiltonianFlow.SmoothnessTransportQuotientTangent

/-!
# Smoothness descends along étale maps at rational points

An étale map preserves the local dimension at a rational lift and
identifies point-valued derivations. The polynomial tangent criterion
then proves smoothness at its image.
-/

noncomputable section

namespace QtSelection.Geometry.HamiltonianFlow

universe u w

/-- The local Krull dimensions at lying-over primes of an étale algebra
over a Noetherian ring are equal. -/
theorem ringKrullDim_atPrime_eq_of_etale
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
    [Algebra.Etale A B] (p : Ideal A) (q : Ideal B) [p.IsPrime] [q.IsPrime] [q.LiesOver p] :
    ringKrullDim (Localization.AtPrime q) = ringKrullDim (Localization.AtPrime p) := by
  let C := Localization.AtPrime p
  let D := Localization.AtPrime q
  let : Algebra C D := Localization.AtPrime.algebraOfLiesOver p q
  let : IsScalarTower A C D := inferInstance
  let : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  let : Module.Flat A D := inferInstance
  let : Module.Flat C D := (Module.flat_iff_of_isLocalization C p.primeCompl D).mpr ‹_›
  let : Algebra.QuasiFinite A D := inferInstance
  let : Algebra.QuasiFinite C D := Algebra.QuasiFinite.of_restrictScalars A C D
  exact QtSelection.Algebra.ringKrullDim_eq_of_flat_quasiFinite (R := C) (S := D)

/-- At a rational point, smoothness descends along an étale map to a
finitely presented polynomial quotient. -/
theorem isSmoothAt_of_etale_over_rational
    {K σ B : Type u} [NontriviallyNormedField K] [Fintype σ]
    [CommRing B] [Algebra K B] [Algebra.FinitePresentation K B]
    {J : Type w} [Fintype J]
    (I : Ideal (MvPolynomial σ K))
    (p : J → MvPolynomial σ K) (hI : Ideal.span (Set.range p) = I)
    (f : (MvPolynomial σ K ⧸ I) →ₐ[K] B) (hf : f.toRingHom.Etale) (e' : B →ₐ[K] K) :
    let e := e'.comp f
    letI : (RingHom.ker e.toRingHom).IsPrime := RingHom.ker_isPrime e.toRingHom
    letI : (RingHom.ker e'.toRingHom).IsPrime := RingHom.ker_isPrime e'.toRingHom
    Algebra.IsSmoothAt K (RingHom.ker e'.toRingHom) → Algebra.IsSmoothAt K (RingHom.ker e.toRingHom) := by
  intro e hSmooth
  let A := MvPolynomial σ K ⧸ I
  let : Algebra A B := f.toAlgebra
  let : IsScalarTower K A B := ⟨fun k a b ↦ by
    change f (k • a) * b = k • (f a * b)
    rw [map_smul, smul_mul_assoc]⟩
  let : Algebra.Etale A B := RingHom.etale_algebraMap.mp hf
  let : Algebra A K := e.toAlgebra
  let : Algebra B K := e'.toAlgebra
  let : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower K A K := ⟨fun k a z ↦ by
    change e (k • a) * z = k • (e a * z)
    rw [map_smul, smul_mul_assoc]⟩
  let : IsScalarTower K B K := IsScalarTower.of_algebraMap_eq fun k ↦ (e'.commutes k).symm
  let P := RingHom.ker e.toRingHom
  let Q := RingHom.ker e'.toRingHom
  let : P.IsPrime := RingHom.ker_isPrime e.toRingHom
  let : Q.IsPrime := RingHom.ker_isPrime e'.toRingHom
  let : Q.LiesOver P := ⟨rfl⟩
  obtain ⟨d, ⟨D⟩, hD⟩ := exists_derivationEquiv_at_smooth_rational e' hSmooth
  have hLoc : ringKrullDim (Localization.AtPrime P) =
      ringKrullDim (Localization.AtPrime Q) := (ringKrullDim_atPrime_eq_of_etale P Q).symm
  let E : Derivation K A K ≃ₗ[K] Derivation K B K :=
    (derivationCompAlgebraMapEquiv (R := K) (A := A) (B := B) (M := K)).symm.restrictScalars K
  have he := ((polynomialTangentEquivDerivation I e p hI).trans (E.trans D)).finrank_eq
  rw [Module.finrank_pi, Fintype.card_fin] at he
  have hp (j : J) : p j ∈ I := hI ▸ Ideal.subset_span (Set.mem_range_self j)
  apply isSmoothAt_of_polynomialTangentFinrank_le_localDimension I e p hp
  rw [he, show ringKrullDim (Localization.AtPrime (RingHom.ker e.toRingHom)) =
    (d : WithBot ℕ∞) from hLoc.trans hD]

/-- Smoothness descends to a rational image under an étale map of
finitely presented algebras over a nontrivially normed field. -/
theorem isSmoothAt_of_etale_rational
    {K A B : Type u} [NontriviallyNormedField K]
    [CommRing A] [Algebra K A] [Algebra.FinitePresentation K A]
    [CommRing B] [Algebra K B] [Algebra.FinitePresentation K B]
    (f : A →ₐ[K] B) (hf : f.toRingHom.Etale) (e' : B →ₐ[K] K) :
    let e := e'.comp f
    letI : (RingHom.ker e.toRingHom).IsPrime := RingHom.ker_isPrime e.toRingHom
    letI : (RingHom.ker e'.toRingHom).IsPrime := RingHom.ker_isPrime e'.toRingHom
    Algebra.IsSmoothAt K (RingHom.ker e'.toRingHom) →
      Algebra.IsSmoothAt K (RingHom.ker e.toRingHom) := by
  intro e hSmooth
  classical
  obtain ⟨d, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType K A)
  let ι := ULift.{u} (Fin d)
  let r := MvPolynomial.renameEquiv K (Equiv.ulift : ι ≃ Fin d)
  let g' := g.comp r.toAlgHom
  let I := RingHom.ker g'.toRingHom
  let a : (MvPolynomial ι K ⧸ I) ≃ₐ[K] A :=
    Ideal.quotientKerAlgEquivOfSurjective (hg.comp r.surjective)
  obtain ⟨s, hs⟩ := I.fg_of_isNoetherianRing
  let p : s → MvPolynomial ι K := Subtype.val
  have hp : Set.range p = (↑s : Set (MvPolynomial ι K)) := by
    ext q
    constructor
    · rintro ⟨⟨r, hr⟩, rfl⟩
      exact hr
    · intro hq
      exact ⟨⟨q, hq⟩, rfl⟩
  have hI : Ideal.span (Set.range p) = I := by rw [hp]; exact hs
  let F : (MvPolynomial ι K ⧸ I) →ₐ[K] B := f.comp a.toAlgHom
  have hF : F.toRingHom.Etale :=
    RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective a.bijective) hf
  have h := isSmoothAt_of_etale_over_rational (K := K) (σ := ι) I p hI F hF e' hSmooth
  let P := RingHom.ker ((e'.comp F).toRingHom)
  let Q := RingHom.ker e.toRingHom
  let : P.IsPrime := RingHom.ker_isPrime (e'.comp F).toRingHom
  let : Q.IsPrime := RingHom.ker_isPrime e.toRingHom
  let eqv := Localization.localAlgEquiv P Q a rfl
  let : Algebra.FormallySmooth K (Localization.AtPrime P) := h
  have hq : Algebra.FormallySmooth K (Localization.AtPrime Q) :=
    (Algebra.FormallySmooth.iff_of_equiv (R := K)
      (A := Localization.AtPrime P) (B := Localization.AtPrime Q) eqv).mp h
  exact hq

end QtSelection.Geometry.HamiltonianFlow
