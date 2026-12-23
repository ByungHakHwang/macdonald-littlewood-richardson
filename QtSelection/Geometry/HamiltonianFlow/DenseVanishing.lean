import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Vanishing on dense subsets of a reduced affine graph
-/

open Set

namespace QtSelection.Geometry.HamiltonianFlow

/-- A function vanishing on a Zariski-dense subset of a reduced affine
closed subscheme belongs to its defining ideal. -/
theorem mem_radicalIdeal_of_vanishing_dense {R : Type*} [CommRing R]
    (I : Ideal R) (hI : I.IsRadical) {S : Set (PrimeSpectrum R)} {f : R}
    (hDense : PrimeSpectrum.zeroLocus (I : Set R) ⊆ closure S)
    (hf : ∀ x ∈ S, f ∈ x.asIdeal) : f ∈ I := by
  have hVan : f ∈ PrimeSpectrum.vanishingIdeal S :=
    (PrimeSpectrum.mem_vanishingIdeal S f).mpr hf
  rw [← PrimeSpectrum.vanishingIdeal_closure] at hVan
  have hGraph := (PrimeSpectrum.vanishingIdeal_anti_mono hDense) hVan
  rwa [PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, hI.radical] at hGraph

end QtSelection.Geometry.HamiltonianFlow
