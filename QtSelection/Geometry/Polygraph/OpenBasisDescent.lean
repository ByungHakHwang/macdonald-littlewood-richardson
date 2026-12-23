import QtSelection.Geometry.Polygraph.PrimeBasisDescent
import QtSelection.Geometry.Polygraph.VerticalPrimeOpen
import Mathlib.RingTheory.Flat.Localization

/-!
# Basis descent from the vertical opens
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

private theorem exists_smul_mem_of_localized_mem
    {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] (D : Submonoid R) [IsLocalization D S]
    (f : M →ₗ[R] N) [IsLocalizedModule D f] (W : Submodule R M) {x : M}
    (hx : f x ∈ W.localized' S D f) : ∃ t : D, (t : R) • x ∈ W := by
  obtain ⟨a, ha, s, hs⟩ := (Submodule.mem_localized' S D f W (f x)).mp hx
  have h : f a = f ((s : R) • x) := by
    rw [map_smul]
    exact IsLocalizedModule.mk'_eq_iff.mp hs
  obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_iff_exists D f).mp h
  refine ⟨t * s, ?_⟩
  change ((t : R) * (s : R)) • x ∈ W
  change (t : R) • a = (t : R) • ((s : R) • x) at ht
  rw [mul_smul, ← ht]
  exact W.smul_mem _ ha

set_option quotPrecheck false
set_option hygiene false
local notation "V" => VerticalRing K ι
set_option hygiene true

variable {R F M N β Λ : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [Field F] [Algebra R F] [IsFractionRing R F] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module F N]

/-- A generic basis extends from principal opens that meet every principal prime. -/
def basisOfSpansOnOpenDenominators (g : M →+ N) (hginj : Function.Injective g)
    (hg : ∀ r x, g (r • x) = (algebraMap R F r) • g x) (b : β → M)
    (hI : LinearIndependent F (fun i ↦ g (b i)))
    (hF : ∀ x, g x ∈ Submodule.span F (Set.range fun i ↦ g (b i)))
    (d : Λ → R) (hD : ∀ p : R, Prime p → ∃ j, ¬ p ∣ d j)
    (hspan : ∀ j : Λ, Submodule.span (Localization.Away (d j))
      (Set.range fun i ↦ LocalizedModule.mkLinearMap (Submonoid.powers (d j)) M (b i)) = ⊤) :
    Module.Basis β R M := by
  refine basisOfClearsAwayFromPrimes g hginj hg b hI hF ?_
  intro x p hp
  obtain ⟨j, hj⟩ := hD p hp
  let D := Submonoid.powers (d j)
  let f := LocalizedModule.mkLinearMap D M
  let W := Submodule.span R (Set.range b)
  have hLoc : W.localized' (Localization.Away (d j)) D f = ⊤ := by
    rw [Submodule.localized'_span, ← Set.range_comp]
    exact hspan j
  have hx : f x ∈ W.localized' (Localization.Away (d j)) D f := by rw [hLoc]; trivial
  obtain ⟨⟨s, ⟨e, rfl⟩⟩, hs⟩ := exists_smul_mem_of_localized_mem D f W hx
  exact ⟨d j ^ e, fun h ↦ hj (hp.dvd_of_dvd_pow h), hs⟩

variable (K : Type*) [Field K] (ι : Type*) [Fintype ι] [LinearOrder ι]

/-- The height-one verification of a polygraph basis may use the opens on which
all vertical pairs except a designated pair have invertible differences. -/
def basisOfSpansOnVerticalOpens {M N β : Type*} [AddCommGroup M] [Module V M]
    [AddCommGroup N] [Module (FractionRing V) N]
    (g : M →+ N) (hginj : Function.Injective g)
    (hg : ∀ r x, g (r • x) = (algebraMap V (FractionRing V) r) • g x)
    (b : β → M) (hI : LinearIndependent (FractionRing V) (fun i ↦ g (b i)))
    (hF : ∀ x, g x ∈ Submodule.span (FractionRing V) (Set.range fun i ↦ g (b i)))
    (hspan : ∀ q : Option (ι × ι),
      Submodule.span (Localization.Away (verticalOpenDenominator K ι q))
        (Set.range fun i ↦ LocalizedModule.mkLinearMap
          (Submonoid.powers (verticalOpenDenominator K ι q)) M (b i)) = ⊤) :
    Module.Basis β V M :=
  basisOfSpansOnOpenDenominators g hginj hg b hI hF
    (verticalOpenDenominator K ι) (fun _ hp ↦ exists_verticalOpenDenominator_not_dvd K ι hp) hspan

end QtSelection.Geometry.Polygraph
