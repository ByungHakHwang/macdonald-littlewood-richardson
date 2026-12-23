import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Deciding localized ideal equality at primes of the original ring
-/

noncomputable section

namespace QtSelection.Algebra

variable {A : Type*} [CommRing A] (M : Submonoid A)
variable (B : Type*) [CommRing B] [Algebra A B] [IsLocalization M B]

private theorem map_ideal_le_of_atPrime_le (I J : Ideal A)
    (h : ∀ (P : Ideal A) [P.IsPrime], Disjoint (P : Set A) M →
      I.map (algebraMap A (Localization.AtPrime P)) ≤ J.map (algebraMap A (Localization.AtPrime P))) :
    I.map (algebraMap A B) ≤ J.map (algebraMap A B) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  change algebraMap A B a ∈ J.map (algebraMap A B)
  apply (IsLocalization.algebraMap_mem_map_algebraMap_iff M B J a).mpr
  by_contra hClears
  let C := J.colon (Ideal.span {a})
  have hDis : Disjoint (C : Set A) M := Set.disjoint_left.mpr fun t ht hM ↦
    hClears ⟨t, hM, Ideal.mem_colon_span_singleton.mp ht⟩
  obtain ⟨P, hPrime, hC, hP⟩ := C.exists_le_prime_disjoint M hDis
  let : P.IsPrime := hPrime
  have haP := h P hP (Ideal.mem_map_of_mem (algebraMap A (Localization.AtPrime P)) ha)
  obtain ⟨t, ht, hta⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl (Localization.AtPrime P) J a).mp haP
  exact ht (hC (Ideal.mem_colon_span_singleton.mpr hta))

/-- Ideal equality at every prime disjoint from the denominators gives
equality after localizing at those denominators. -/
theorem map_ideal_eq_of_atPrime_eq (I J : Ideal A)
    (h : ∀ (P : Ideal A) [P.IsPrime], Disjoint (P : Set A) M →
      I.map (algebraMap A (Localization.AtPrime P)) = J.map (algebraMap A (Localization.AtPrime P))) :
    I.map (algebraMap A B) = J.map (algebraMap A B) :=
  le_antisymm (map_ideal_le_of_atPrime_le M B I J fun P _ hP ↦ (h P hP).le)
    (map_ideal_le_of_atPrime_le M B J I fun P _ hP ↦ (h P hP).ge)

/-- Radicality on all such prime stalks descends to the localized ideal. -/
theorem map_ideal_isRadical_of_atPrime (I : Ideal A)
    (h : ∀ (P : Ideal A) [P.IsPrime], Disjoint (P : Set A) M →
      (I.map (algebraMap A (Localization.AtPrime P))).IsRadical) :
    (I.map (algebraMap A B)).IsRadical := by
  have he := map_ideal_eq_of_atPrime_eq M B I I.radical fun P _ hP ↦ by
    rw [IsLocalization.map_radical P.primeCompl (Localization.AtPrime P)]
    exact (h P hP).radical.symm
  rw [IsLocalization.map_radical M B] at he
  exact Ideal.radical_eq_iff.mp he.symm

variable {V : Type*} [CommRing V] [Algebra V A] (Q : Ideal V) [Q.IsPrime]

/-- Haiman's vertical localization comparison. Every prime used in the
vertical localization lies over a prime contained in (Q). -/
theorem map_ideal_eq_of_atPrime_eq_over (I J : Ideal A)
    (h : ∀ (P : Ideal A) [P.IsPrime], P.comap (algebraMap V A) ≤ Q →
      I.map (algebraMap A (Localization.AtPrime P)) = J.map (algebraMap A (Localization.AtPrime P))) :
    let T := Localization (Q.primeCompl.map (algebraMap V A))
    I.map (algebraMap A T) = J.map (algebraMap A T) := by
  dsimp only
  let M := Q.primeCompl.map (algebraMap V A)
  refine map_ideal_eq_of_atPrime_eq M (Localization M) I J fun P _ hP ↦ h P ?_
  intro v hv
  by_contra hvQ
  exact (Set.disjoint_left.mp hP) hv (Submonoid.mem_map.mpr ⟨v, hvQ, rfl⟩)

end QtSelection.Algebra
