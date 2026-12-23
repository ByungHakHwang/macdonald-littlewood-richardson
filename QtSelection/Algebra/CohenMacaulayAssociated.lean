module

public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.RingTheory.Depth.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.Ideal.Height

/-!
# Absence of embedded associated primes from local Cohen–Macaulayness
-/

public section

open IsLocalRing

namespace QtSelection.Algebra

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- In a Noetherian local ring, a module with an associated maximal ideal
has depth zero. -/
theorem localDepth_eq_zero_of_maximalIdeal_associated [IsLocalRing R]
    {M : Type u} [AddCommGroup M] [Module R M]
    (h : maximalIdeal R ∈ associatedPrimes R M) :
    IsLocalRing.depth (ModuleCat.of R M) = 0 := by
  obtain ⟨hPrime, x, hx⟩ := isAssociatedPrime_iff.mp h
  have hx₀ : x ≠ 0 := by
    intro e
    subst x
    apply hPrime.ne_top
    ext r
    rw [hx, Submodule.mem_colon_singleton]
    simp
  let f : R →ₗ[R] M := LinearMap.toSpanSingleton R M x
  have hker : (maximalIdeal R : Submodule R R) ≤ LinearMap.ker f := by
    intro r hr
    rw [hx, Submodule.mem_colon_singleton] at hr
    exact hr
  let g : (R ⧸ maximalIdeal R) →ₗ[R] M := (maximalIdeal R).liftQ f hker
  let e := Shrink.linearEquiv R (R ⧸ maximalIdeal R)
  let l := g.comp e.toLinearMap
  have hl : l ≠ 0 := by
    intro hzero
    apply hx₀
    have h₁ := DFunLike.congr_fun hzero (e.symm (Ideal.Quotient.mk (maximalIdeal R) 1))
    have h₂ : g (Ideal.Quotient.mk (maximalIdeal R) 1) = 0 := by
      simpa only [l, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        LinearMap.zero_apply] using h₁
    change f 1 = 0 at h₂
    simpa only [f, LinearMap.toSpanSingleton_apply_one] using h₂
  exact (ModuleCat.depth_eq_zero_iff_nontrivial_linearMap _ _).mpr (nontrivial_of_ne l 0 hl)

/-- A module localized at an associated prime has depth zero. -/
theorem localizedModuleDepth_eq_zero_at_associated {M : Type u} [AddCommGroup M] [Module R M]
    {p : Ideal R} (hp : p ∈ associatedPrimes R M) :
    letI : p.IsPrime := hp.isPrime
    IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p) (LocalizedModule.AtPrime p M)) = 0 := by
  let hPrime : p.IsPrime := hp.isPrime
  let A := Localization.AtPrime p
  let hLoc : IsNoetherianRing A := IsLocalization.isNoetherianRing p.primeCompl A inferInstance
  exact localDepth_eq_zero_of_maximalIdeal_associated
    (Module.associatedPrimes.mem_associatedPrimes_atPrime_of_mem_associatedPrimes hp)

/-- The local ring at an associated prime has depth zero. -/
theorem localizedDepth_eq_zero_at_associated {p : Ideal R}
    (hp : p ∈ associatedPrimes R R) :
    letI : p.IsPrime := hp.isPrime
    IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) = 0 := by
  let hPrime : p.IsPrime := hp.isPrime
  let A := Localization.AtPrime p
  let hLoc : IsNoetherianRing A := IsLocalization.isNoetherianRing p.primeCompl A inferInstance
  apply localDepth_eq_zero_of_maximalIdeal_associated
  apply Module.associatedPrimes.mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule
    p.primeCompl (Algebra.linearMap R A)
  change (maximalIdeal A).under R ∈ associatedPrimes R R
  rwa [Localization.AtPrime.under_maximalIdeal]

/-- A Noetherian ring whose prime localizations have depth equal to
Krull dimension has no embedded associated primes. -/
theorem associatedPrimes_subset_minimalPrimes_of_localDepth_eq_krullDim
    (hCM : ∀ (p : Ideal R) [p.IsPrime],
      (↑(IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p))) :
        WithBot ℕ∞) = ringKrullDim (Localization.AtPrime p)) :
    associatedPrimes R R ⊆ minimalPrimes R := by
  intro p hp
  let hPrime : p.IsPrime := hp.isPrime
  apply Ideal.height_eq_zero_iff.mp
  apply WithBot.coe_injective
  rw [← IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p), ← hCM p,
    localizedDepth_eq_zero_at_associated hp, WithBot.coe_zero]

end QtSelection.Algebra
