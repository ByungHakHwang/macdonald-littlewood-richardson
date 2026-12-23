import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Dense principal opens in noetherian spectra

A dense open contains the generic point of each irreducible component.
Finite prime avoidance selects a single equation for the closed complement
which is nonzero at all of those generic points.
-/

namespace QtSelection.Geometry

variable {A : Type*} [CommRing A] [IsNoetherianRing A]

private theorem minimalPrime_mem_dense_open {W : Set (PrimeSpectrum A)}
    (hW : IsOpen W) (hDense : Dense W) {I : Ideal A} (hI : I ∈ minimalPrimes A) :
    (⟨I, hI.1.1⟩ : PrimeSpectrum A) ∈ W := by
  let p : PrimeSpectrum A := ⟨I, hI.1.1⟩
  have hComponent : PrimeSpectrum.zeroLocus (I : Set A) ∈ irreducibleComponents (PrimeSpectrum A) := by
    rw [← PrimeSpectrum.zeroLocus_minimalPrimes A]
    exact ⟨I, hI, rfl⟩
  obtain ⟨V, hOpen, hNonempty, hV⟩ :=
    TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ hComponent
  obtain ⟨x, hx⟩ := hDense.inter_open_nonempty V hOpen hNonempty
  have hSpecializes : p ⤳ x := specializes_iff_mem_closure.mpr <| by
    rw [PrimeSpectrum.closure_singleton]
    exact hV hx.1
  exact hSpecializes.mem_open hW hx.2

/-- A dense open of a noetherian spectrum contains a dense principal open. -/
theorem exists_dense_basicOpen_subset {W : Set (PrimeSpectrum A)}
    (hW : IsOpen W) (hDense : Dense W) :
    ∃ s : A, Dense (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum A)) ∧
      (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum A)) ⊆ W := by
  let I := PrimeSpectrum.vanishingIdeal Wᶜ
  have hZeroLocus : PrimeSpectrum.zeroLocus (I : Set A) = Wᶜ := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hW.isClosed_compl.closure_eq]
  have hNotLe (p : Ideal A) (hp : p ∈ minimalPrimes A) : ¬ I ≤ p := by
    intro hIp
    let x : PrimeSpectrum A := ⟨p, hp.1.1⟩
    have hx : x ∈ PrimeSpectrum.zeroLocus (I : Set A) :=
      (PrimeSpectrum.mem_zeroLocus x _).mpr hIp
    rw [hZeroLocus] at hx
    exact hx (minimalPrime_mem_dense_open hW hDense hp)
  have hAvoid : ¬ ((I : Set A) ⊆ ⋃ p ∈ minimalPrimes A, (p : Set A)) := by
    intro hCover
    obtain ⟨p, hp, hIp⟩ := (Ideal.subset_union_prime_finite
      (minimalPrimes.finite_of_isNoetherianRing A) (f := id) ⊥ ⊥
      (fun p hp _ _ ↦ hp.1.1) (I := I)).mp hCover
    exact hNotLe p hp hIp
  obtain ⟨s, hsI, hsNotUnion⟩ := Set.not_subset.mp hAvoid
  have hsNotMem (p : Ideal A) (hp : p ∈ minimalPrimes A) : s ∉ p := by
    intro hs
    exact hsNotUnion (Set.mem_iUnion₂.mpr ⟨p, hp, hs⟩)
  refine ⟨s, ?_, ?_⟩
  · rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away s) s]
    change DenseRange (PrimeSpectrum.comap (algebraMap A (Localization.Away s)))
    apply (PrimeSpectrum.denseRange_comap_iff_minimalPrimes _).mpr
    intro p hp
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away s) s]
    exact (PrimeSpectrum.mem_basicOpen s _).mpr (hsNotMem p hp)
  · intro x hx
    by_contra hxW
    have hZero : x ∈ PrimeSpectrum.zeroLocus (I : Set A) := by
      rwa [hZeroLocus]
    exact ((PrimeSpectrum.mem_basicOpen s x).mp hx) ((PrimeSpectrum.mem_zeroLocus x _).mp hZero hsI)

end QtSelection.Geometry
