import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# A dense principal open detects scalars

Over a reduced ring, localization at a dense principal open is injective.
The spectral image of the localization is the principal open, and density
makes the kernel of the scalar map lie in the nilradical.
-/

namespace QtSelection.Geometry

variable {A : Type*} [CommRing A] [IsReduced A]
  (B : Type*) [CommSemiring B]

/-- A map from a reduced ring is injective exactly when its map on prime
spectra has dense range. -/
theorem denseRange_primeSpectrumComap_iff_injective (f : A →+* B) :
    DenseRange (PrimeSpectrum.comap f) ↔ Function.Injective f := by
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, nilradical_eq_zero,
    Ideal.zero_eq_bot, le_bot_iff, RingHom.injective_iff_ker_eq_bot]

variable [Algebra A B]

/-- A principal open in the spectrum of a reduced ring is dense exactly
when the associated localization map is injective. -/
theorem dense_basicOpen_iff_algebraMap_injective (s : A) [IsLocalization.Away s B] :
    Dense (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum A)) ↔
      Function.Injective (algebraMap A B) := by
  rw [← PrimeSpectrum.localization_away_comap_range B s]
  exact denseRange_primeSpectrumComap_iff_injective B (algebraMap A B)

/-- An element of a reduced ring is detected after localizing at the
defining element of a dense principal open. -/
theorem algebraMap_injective_of_dense_basicOpen (s : A) [IsLocalization.Away s B]
    (h : Dense (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum A))) :
    Function.Injective (algebraMap A B) :=
  (dense_basicOpen_iff_algebraMap_injective B s).mp h

end QtSelection.Geometry
