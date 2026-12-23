import QtSelection.Algebra.LocalDepthDimension

/-!
# Prime-local depth of regular-sequence quotients
-/

open CategoryTheory Ideal RingTheory.Sequence

namespace QtSelection.Algebra

universe u

/-- Local ring isomorphisms preserve the depth of the regular module. -/
theorem localDepth_eq_of_ringEquiv {A B : Type u} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B] (e : A ≃+* B) :
    IsLocalRing.depth (ModuleCat.of B B) = IsLocalRing.depth (ModuleCat.of A A) := by
  let : Algebra A B := e.toRingHom.toAlgebra
  let f := Algebra.linearMap A B
  have hf : Function.Bijective f := e.bijective
  let l : A ≃ₗ[A] B := LinearEquiv.ofBijective f hf
  have : Module.Finite A B := Module.Finite.of_surjective f hf.2
  have : IsLocalHom (algebraMap A B) := IsLocalHom.of_surjective _ hf.2
  rw [← localDepth_eq_of_surjective (R := A) (S := B) (M := B) hf.2,
    ← IsLocalRing.depth_eq_of_iso l.toModuleIso]

/-- Local ring isomorphisms preserve Cohen–Macaulayness. -/
theorem localDepth_eq_ringKrullDim_of_ringEquiv {A B : Type u} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B] (e : A ≃+* B)
    (hCM : (IsLocalRing.depth (ModuleCat.of A A) : WithBot ℕ∞) = ringKrullDim A) :
    (IsLocalRing.depth (ModuleCat.of B B) : WithBot ℕ∞) = ringKrullDim B := by
  rw [localDepth_eq_of_ringEquiv e, hCM, ringKrullDim_eq_of_ringEquiv e]

/-- Localizing a quotient at a prime is the quotient of the local ring by
the image ideal. -/
noncomputable def atPrimeQuotientRingEquiv {A : Type u} [CommRing A]
    (I : Ideal A) (Q : Ideal (A ⧸ I)) [Q.IsPrime] :
    let P := Q.comap (Ideal.Quotient.mk I)
    (Localization.AtPrime P ⧸ I.map (algebraMap A (Localization.AtPrime P))) ≃+*
      Localization.AtPrime Q := by
  let P := Q.comap (Ideal.Quotient.mk I)
  let B := Localization.AtPrime P
  let T := B ⧸ I.map (algebraMap A B)
  let : Q.LiesOver P := ⟨rfl⟩
  have hSub := Ideal.algebraMapSubmonoid_primeCompl_of_liesOver_surjective Q P
    (Ideal.Quotient.mk_surjective (I := I))
  have : IsLocalization (Algebra.algebraMapSubmonoid (A ⧸ I) P.primeCompl) T :=
    inferInstanceAs (IsLocalization (Algebra.algebraMapSubmonoid (A ⧸ I) P.primeCompl)
      (Localization.AtPrime P ⧸ I.map (algebraMap A (Localization.AtPrime P))))
  have : IsLocalization.AtPrime T Q := by
    change IsLocalization Q.primeCompl T
    rw [← hSub]
    infer_instance
  exact (IsLocalization.algEquiv Q.primeCompl T (Localization.AtPrime Q)).toRingEquiv

/-- A quotient is Cohen–Macaulay at each prime whose preimage is
Cohen–Macaulay and at which the defining list is regular. -/
theorem localDepth_atPrime_eq_ringKrullDim_quotient_of_isRegular {R : Type u} [CommRing R]
    [IsNoetherianRing R] (rs : List R) (I : Ideal R) (hI : I = Ideal.ofList rs)
    (Q : Ideal (R ⧸ I)) [Q.IsPrime]
    (hCM : let P := Q.comap (Ideal.Quotient.mk I)
      (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime P) (Localization.AtPrime P)) : WithBot ℕ∞) =
        ringKrullDim (Localization.AtPrime P))
    (hReg : let P := Q.comap (Ideal.Quotient.mk I)
      IsRegular (Localization.AtPrime P) (rs.map (algebraMap R (Localization.AtPrime P)))) :
    (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime Q) (Localization.AtPrime Q)) : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime Q) := by
  subst I
  let I := Ideal.ofList rs
  let P := Q.comap (Ideal.Quotient.mk I)
  let A := Localization.AtPrime P
  let a := rs.map (algebraMap R A)
  let J : Ideal A := Ideal.ofList a
  let : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr (ofList_ne_top_of_isRegular a hReg)
  have : IsLocalRing (A ⧸ J) := IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have e₁ : (A ⧸ J) ≃+* (A ⧸ I.map (algebraMap R A)) :=
    Ideal.quotEquivOfEq (Ideal.map_ofList (algebraMap R A) rs).symm
  exact localDepth_eq_ringKrullDim_of_ringEquiv (e₁.trans (atPrimeQuotientRingEquiv I Q))
    (localDepth_eq_ringKrullDim_quotient_of_isRegular a hReg hCM)

end QtSelection.Algebra
