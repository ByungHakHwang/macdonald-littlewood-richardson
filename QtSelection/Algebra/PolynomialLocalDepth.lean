import QtSelection.Algebra.LocalDepthAtPrimeQuotient
import Mathlib.RingTheory.RegularLocalRing.Polynomial

/-!
# Cohen–Macaulay prime stalks of polynomial algebras
-/

open CategoryTheory Ideal IsLocalRing RingTheory.Sequence
open scoped Polynomial Pointwise

namespace QtSelection.Algebra

universe u

private theorem isWeaklyRegular_append_monic {R : Type u} [CommRing R] (rs : List R)
    (hReg : IsWeaklyRegular R rs) (f : R[X]) (hMonic : f.Monic) :
    IsWeaklyRegular R[X] (rs.map Polynomial.C ++ [f]) := by
  refine (isWeaklyRegular_append_iff _ _ _).mpr ⟨hReg.of_flat, ?_⟩
  rw [isWeaklyRegular_singleton_iff]
  let I : Ideal R := Ideal.ofList rs
  have heq : Ideal.ofList (rs.map Polynomial.C) • (⊤ : Ideal R[X]) = I.map Polynomial.C := by
    simp [I]
  let e : (R[X] ⧸ (Ideal.ofList (rs.map Polynomial.C) • (⊤ : Ideal R[X]))) ≃+* (R ⧸ I)[X] :=
    (Ideal.quotEquivOfEq heq).trans (I.polynomialQuotientEquivQuotientPolynomial.symm)
  have hmap : e (Ideal.Quotient.mk _ f) = f.map (Ideal.Quotient.mk I) :=
    I.polynomialQuotientEquivQuotientPolynomial_symm_mk f
  intro x y hxy
  change Ideal.Quotient.mk _ f * x = Ideal.Quotient.mk _ f * y at hxy
  apply e.injective
  apply (hMonic.map (Ideal.Quotient.mk I)).isRegular.left
  simpa only [← hmap, ← map_mul] using congrArg e hxy

private theorem polynomial_prime_isMaximal_of_ne_map {R : Type u} [CommRing R] [IsLocalRing R]
    (p : Ideal R[X]) [p.IsPrime] (h : p.comap Polynomial.C = maximalIdeal R)
    (hne : p ≠ (maximalIdeal R).map Polynomial.C) : p.IsMaximal := by
  let I := maximalIdeal R
  let : Field (R ⧸ I) := Ideal.Quotient.field I
  let f := (Polynomial.mapRingHom (Ideal.Quotient.mk I))
  have hf : Function.Surjective f := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hker : RingHom.ker f = I.map Polynomial.C := by
    rw [Polynomial.ker_mapRingHom, Ideal.mk_ker]
  have hle : I.map Polynomial.C ≤ p := by
    simpa only [I, h] using (Ideal.map_comap_le (f := Polynomial.C) (K := p))
  have hcomap : (p.map f).comap f = p := by
    rw [Ideal.comap_map_of_surjective f hf]
    have : (⊥ : Ideal (R ⧸ I)[X]).comap f = RingHom.ker f := rfl
    rw [this, hker, sup_eq_left.mpr hle]
  have hp' : (p.map f).IsPrime := Ideal.map_isPrime_of_surjective hf (hker ▸ hle)
  have hne' : p.map f ≠ ⊥ := by
    intro ht
    apply hne
    rw [← hcomap, ht]
    exact hker
  have : (p.map f).IsMaximal := IsPrime.to_maximal_ideal hne'
  rw [← hcomap]
  exact Ideal.comap_isMaximal_of_surjective f hf

/-- The polynomial extension of a Cohen–Macaulay local ring is
Cohen–Macaulay at primes lying over its maximal ideal. -/
theorem localDepth_atPrime_polynomial_eq_ringKrullDim_of_over_maximal {R : Type u}
    [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (p : Ideal R[X]) [p.IsPrime] (hp : p.comap Polynomial.C = maximalIdeal R)
    (hCM : (IsLocalRing.depth (ModuleCat.of R R) : WithBot ℕ∞) = ringKrullDim R) :
    (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime p) := by
  let A := Localization.AtPrime p
  let f := algebraMap R[X] A
  have hmem (x : R[X]) (hx : x ∈ p) : f x ∈ maximalIdeal A :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff A p x).mpr hx
  obtain ⟨d, hd⟩ := exists_nat_eq_ringKrullDim (R := R)
  have hdepth : (d : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R R) := by
    apply WithBot.coe_le_coe.mp
    rw [hCM, hd]
    norm_cast
  obtain ⟨rs, hlen, hrsmem, hrs⟩ := exists_regular_list_of_le_localDepth hdepth
  have hdepthList (ys : List R[X]) (hys : IsWeaklyRegular R[X] ys) (hm : ∀ r ∈ ys, r ∈ p) :
      (ys.length : WithBot ℕ∞) ≤ (IsLocalRing.depth (ModuleCat.of A A) : WithBot ℕ∞) := by
    have hm' : ∀ r ∈ ys.map f, r ∈ maximalIdeal A := by
      intro r hr
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      exact hmem s (hm s hs)
    have hWeak : IsWeaklyRegular A (ys.map f) :=
      hys.of_isLocalization A p.primeCompl
    have hReg := (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal
      (M := A) hm').mpr hWeak
    have hBound := le_idealDepth_of_regular_list
      (ideal_smul_top_lt_top_of_ne_top (R := A) (M := A) IsPrime.ne_top') hReg hm'
    exact_mod_cast (show (ys.length : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of A A) by
      simpa [IsLocalRing.depth] using hBound)
  have hListP : ∀ r ∈ rs.map Polynomial.C, r ∈ p := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    change s ∈ p.comap Polynomial.C
    rw [hp]
    exact hrsmem s hs
  apply le_antisymm localDepth_le_ringKrullDim
  by_cases hEq : p = (maximalIdeal R).map Polynomial.C
  · have hHeight := congrArg Ideal.height hEq
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p, hHeight, Polynomial.height_map_C,
      maximalIdeal_height_eq_ringKrullDim, hd]
    simpa [hlen] using hdepthList (rs.map Polynomial.C) hrs.1.of_flat hListP
  · have : p.IsMaximal := polynomial_prime_isMaximal_of_ne_map p hp hEq
    have : p.LiesOver (maximalIdeal R) := ⟨hp.symm⟩
    obtain ⟨y, hy, hP⟩ := Polynomial.exists_monic_span_sup_map_eq R p
      (hp.symm ▸ inferInstanceAs ((maximalIdeal R).IsMaximal)) (by simpa only [hp] using hEq)
    have hyP : y ∈ p := by
      rw [hP]
      exact (le_sup_right : Ideal.span {y} ≤ _ ⊔ Ideal.span {y}) (Ideal.mem_span_singleton_self y)
    have hAll : ∀ r ∈ rs.map Polynomial.C ++ [y], r ∈ p := by
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hListP r hr
      · simpa only [List.mem_singleton.mp hr] using hyP
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p,
      Polynomial.height_eq_height_add_one (maximalIdeal R) p, WithBot.coe_add,
      maximalIdeal_height_eq_ringKrullDim, hd, WithBot.coe_one]
    simpa [hlen, Nat.cast_add] using
      hdepthList (rs.map Polynomial.C ++ [y]) (isWeaklyRegular_append_monic rs hrs.1 y hy) hAll


/-- Polynomial extension preserves Cohen–Macaulayness at all prime localizations. -/
theorem localDepth_atPrime_polynomial_eq_ringKrullDim {R : Type u} [CommRing R]
    [IsNoetherianRing R]
    (hCM : ∀ (q : Ideal R) [q.IsPrime],
      (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime q) (Localization.AtPrime q)) : WithBot ℕ∞) =
        ringKrullDim (Localization.AtPrime q))
    (p : Ideal R[X]) [p.IsPrime] :
    (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime p) := by
  let q := p.comap Polynomial.C
  let S := (Localization.AtPrime q)[X]
  let M := Submonoid.map Polynomial.C.toMonoidHom q.primeCompl
  let : Algebra R[X] S := Polynomial.algebra R (Localization.AtPrime q)
  have : IsLocalization M S := Polynomial.isLocalization _ _
  let P := p.map (algebraMap R[X] S)
  have hDisjoint : Disjoint (M : Set R[X]) (p : Set R[X]) := by
    simpa [M, q] using! Set.disjoint_image_left.mpr
      (Set.disjoint_compl_left_iff_subset.mpr (fun _ a ↦ a))
  have : P.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M S p ‹_› hDisjoint
  have hUnder : P.under R[X] = p :=
    IsLocalization.under_map_of_isPrime_disjoint M S ‹_› hDisjoint
  have : IsLocalization.AtPrime (Localization.AtPrime P) p := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (Localization.AtPrime P) P
    exact hUnder.symm
  have hMax : P.comap Polynomial.C = maximalIdeal (Localization.AtPrime q) := by
    rw [← IsLocalization.map_under q.primeCompl _ (comap Polynomial.C P),
      ← IsLocalization.map_under q.primeCompl _ (maximalIdeal (Localization.AtPrime q))]
    simp only [comap_comap, S, P]
    rw [← Polynomial.algebraMap_eq (R := Localization.AtPrime q),
      ← IsScalarTower.algebraMap_eq R (Localization.AtPrime q) (Localization.AtPrime q)[X],
      IsScalarTower.algebraMap_eq R R[X] (Localization.AtPrime q)[X], ← comap_comap,
      ← Ideal.under_def R[X], IsLocalization.under_map_of_isPrime_disjoint M S ‹_› hDisjoint]
    simp [q, IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime q) q]
  exact localDepth_eq_ringKrullDim_of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime P) (Localization.AtPrime p)).toRingEquiv
    (localDepth_atPrime_polynomial_eq_ringKrullDim_of_over_maximal P hMax (hCM q))

private theorem localDepth_atPrime_eq_ringKrullDim_of_ringEquiv {R S : Type u}
    [CommRing R] [CommRing S] [IsNoetherianRing R] [IsNoetherianRing S] (e : R ≃+* S)
    (hCM : ∀ (q : Ideal R) [q.IsPrime],
      (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime q) (Localization.AtPrime q)) : WithBot ℕ∞) =
        ringKrullDim (Localization.AtPrime q))
    (p : Ideal S) [p.IsPrime] :
    (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime p) :=
  localDepth_eq_ringKrullDim_of_ringEquiv (Localization.localRingEquiv (p.comap e) p e rfl)
    (hCM (p.comap e))

private theorem localDepth_atPrime_field_eq_ringKrullDim (K : Type u) [Field K]
    (p : Ideal K) [p.IsPrime] :
    (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime p) := by
  apply le_antisymm localDepth_le_ringKrullDim
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p,
    show p.height = 0 from (congrArg Ideal.height (p.eq_bot_or_top.resolve_right IsPrime.ne_top')).trans
      Ideal.height_bot, WithBot.coe_zero]
  exact_mod_cast (zero_le : 0 ≤ IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p)
    (Localization.AtPrime p)))

/-- Prime stalks of finite-variable polynomial algebras over fields are Cohen–Macaulay. -/
theorem localDepth_atPrime_mvPolynomial_eq_ringKrullDim (K : Type u) [Field K]
    (ι : Type) [Finite ι] (p : Ideal (MvPolynomial ι K)) [p.IsPrime] :
    (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime p) := by
  classical
  let P (σ : Type) := ∀ (_ : Finite σ) (q : Ideal (MvPolynomial σ K)) [q.IsPrime],
    (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime q) (Localization.AtPrime q)) : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime q)
  have hP : P ι := by
    refine Finite.induction_empty_option (P := P) ?_ ?_ ?_ ι
    · intro α β e IH hβ
      let : Finite β := hβ
      let : Finite α := Finite.of_equiv β e.symm
      exact localDepth_atPrime_eq_ringKrullDim_of_ringEquiv
        (MvPolynomial.renameEquiv K e).toRingEquiv (IH ‹Finite α›)
    · intro _
      exact localDepth_atPrime_eq_ringKrullDim_of_ringEquiv (MvPolynomial.isEmptyRingEquiv K _).symm
        (localDepth_atPrime_field_eq_ringKrullDim K)
    · intro α _ IH _
      exact localDepth_atPrime_eq_ringKrullDim_of_ringEquiv (MvPolynomial.optionEquivLeft K _).toRingEquiv.symm
        (localDepth_atPrime_polynomial_eq_ringKrullDim (IH inferInstance))
  exact hP ‹Finite ι› p

end QtSelection.Algebra
