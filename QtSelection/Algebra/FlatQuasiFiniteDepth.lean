import QtSelection.Algebra.LocalDepthDimension
import Mathlib.RingTheory.QuasiFinite.Basic

/-!
# Cohen–Macaulayness along flat quasi-finite maps
-/

open CategoryTheory Ideal IsLocalRing

namespace QtSelection.Algebra

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

section Local

variable [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    [IsLocalHom (algebraMap R S)] [Module.Flat R S] [Algebra.QuasiFinite R S]

/-- Flat quasi-finite local extensions preserve local dimension. -/
theorem ringKrullDim_eq_of_flat_quasiFinite : ringKrullDim S = ringKrullDim R := by
  let I := (maximalIdeal R).map (algebraMap R S)
  let f := Ideal.Quotient.mk I
  let J := maximalIdeal S
  have hIJ : I ≤ J := IsLocalRing.map_maximalIdeal_le _
  let : J.LiesOver (maximalIdeal R) := ⟨(IsLocalRing.maximalIdeal_comap _).symm⟩
  have hcomap : (J.map f).comap f = J := Ideal.comap_map_mk hIJ
  have : (J.map f).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hIJ
  have hMin : J.map f ∈ minimalPrimes (S ⧸ I) := by
    refine ⟨⟨inferInstance, bot_le⟩, fun q hq hqJ ↦ ?_⟩
    let q' := q.comap f
    have : q'.IsPrime := hq.1.comap f
    have hq'J : q' ≤ J := hcomap ▸ Ideal.comap_mono hqJ
    have hmq : maximalIdeal R ≤ q'.under R := by
      apply Ideal.map_le_iff_le_comap.mp
      intro s hs
      exact (show f s ∈ q from (Ideal.Quotient.eq_zero_iff_mem.mpr hs).symm ▸ q.zero_mem)
    have hUnder : q'.under R = J.under R := by
      change q'.under R = (maximalIdeal S).comap (algebraMap R S)
      rw [IsLocalRing.maximalIdeal_comap]
      exact le_antisymm (IsLocalRing.le_maximalIdeal_of_isPrime _) hmq
    have hh := Algebra.QuasiFinite.eq_of_le_of_under_eq q' J hq'J hUnder
    rw [← hh, Ideal.map_comap_of_surjective f Ideal.Quotient.mk_surjective]
  calc
    ringKrullDim S = (J.height : WithBot ℕ∞) := maximalIdeal_height_eq_ringKrullDim.symm
    _ = ((maximalIdeal R).height : WithBot ℕ∞) := by
      rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal R) J,
        (Ideal.height_eq_zero_iff.mpr hMin), add_zero]
    _ = ringKrullDim R := maximalIdeal_height_eq_ringKrullDim

/-- A flat quasi-finite local extension of a Cohen–Macaulay ring is Cohen–Macaulay. -/
theorem localDepth_eq_ringKrullDim_of_flat_quasiFinite
    (hCM : (IsLocalRing.depth (ModuleCat.of R R) : WithBot ℕ∞) = ringKrullDim R) :
    (IsLocalRing.depth (ModuleCat.of S S) : WithBot ℕ∞) = ringKrullDim S :=
  localDepth_eq_ringKrullDim_of_flat ringKrullDim_eq_of_flat_quasiFinite hCM

end Local

/-- Flat quasi-finite algebras inherit Cohen–Macaulayness at every prime. -/
theorem localDepth_atPrime_eq_ringKrullDim_of_flat_quasiFinite
    [IsNoetherianRing R] [IsNoetherianRing S] [Module.Flat R S]
    (P : Ideal S) [P.IsPrime] [Algebra.QuasiFiniteAt R P]
    (hCM : (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime (P.under R))
      (Localization.AtPrime (P.under R))) : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime (P.under R))) :
    (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime P)
      (Localization.AtPrime P)) : WithBot ℕ∞) = ringKrullDim (Localization.AtPrime P) := by
  let p := P.under R
  let : P.LiesOver p := ⟨rfl⟩
  let A := Localization.AtPrime p
  let B := Localization.AtPrime P
  let : Algebra A B := Localization.AtPrime.algebraOfLiesOver p P
  let : IsScalarTower R A B := inferInstanceAs
    (IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime P))
  have : Module.Flat R B := inferInstance
  have : Module.Flat A B := (Module.flat_iff_of_isLocalization A p.primeCompl B).mpr ‹_›
  have : Algebra.QuasiFinite R B := inferInstanceAs (Algebra.QuasiFinite R (Localization.AtPrime P))
  have : Algebra.QuasiFinite A B := Algebra.QuasiFinite.of_restrictScalars R A B
  exact localDepth_eq_ringKrullDim_of_flat_quasiFinite hCM

end QtSelection.Algebra
