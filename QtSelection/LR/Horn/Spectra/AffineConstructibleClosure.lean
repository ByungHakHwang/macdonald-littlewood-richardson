import QtSelection.LR.Horn.Spectra.AffinePrimeOpenDensity
import QtSelection.LR.Horn.Spectra.ConstructibleLocallyClosed
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Euclidean and Zariski closure of complex constructible sets

Principal open density on prime affine zero loci extends over finitely
many irreducible components and locally closed strata.
-/

noncomputable section

open Set Topology

namespace QtSelection.LR.Horn

variable {σ : Type*}

private abbrev closedPoint (x : σ → ℂ) :=
  MvPolynomial.pointToPoint (k := ℂ) (K := ℂ) x

private theorem closedPoint_preimage_zeroLocus (I : Ideal (MvPolynomial σ ℂ)) :
    closedPoint ⁻¹' PrimeSpectrum.zeroLocus (I : Set (MvPolynomial σ ℂ)) =
      MvPolynomial.zeroLocus ℂ I := by
  ext x
  rw [mem_preimage, PrimeSpectrum.mem_zeroLocus, MvPolynomial.mem_zeroLocus_iff]
  change ((I : Set (MvPolynomial σ ℂ)) ⊆ MvPolynomial.vanishingIdeal ℂ {x}) ↔ _
  constructor
  · intro h p hp
    exact (MvPolynomial.mem_vanishingIdeal_singleton_iff x p).mp (h hp)
  · intro h p hp
    exact (MvPolynomial.mem_vanishingIdeal_singleton_iff x p).mpr (h p hp)

private theorem closedPoint_preimage_basicOpen (f : MvPolynomial σ ℂ) :
    closedPoint ⁻¹' (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum (MvPolynomial σ ℂ))) =
      {x : σ → ℂ | MvPolynomial.eval x f ≠ 0} := by
  ext x
  change f ∉ MvPolynomial.vanishingIdeal ℂ {x} ↔ _
  rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
  rfl

private theorem exists_ideal_of_zariski_closed (Z : Set (PrimeSpectrum (MvPolynomial σ ℂ)))
    (hZ : IsClosed Z) : ∃ I : Ideal (MvPolynomial σ ℂ),
      PrimeSpectrum.zeroLocus (I : Set (MvPolynomial σ ℂ)) = Z := by
  obtain ⟨P, hP⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus Z).mp hZ
  exact ⟨Ideal.span P, (PrimeSpectrum.zeroLocus_span P).trans hP.symm⟩

variable [Fintype σ]

private theorem closure_preimage_open_inter_irreducible
    (U Z : Set (PrimeSpectrum (MvPolynomial σ ℂ))) (hU : IsOpen U) (hZ : IsClosed Z)
    (hirr : IsIrreducible Z) :
    closure (closedPoint ⁻¹' (U ∩ Z)) = closedPoint ⁻¹' closure (U ∩ Z) := by
  by_cases he : (U ∩ Z).Nonempty
  · have hSpec : closure (U ∩ Z) = Z := by
      refine Set.Subset.antisymm (closure_minimal inter_subset_right hZ) ?_
      rw [inter_comm U Z]
      exact subset_closure_inter_of_isPreirreducible_of_isOpen hirr.isPreirreducible hU
        (inter_comm U Z ▸ he)
    obtain ⟨J, hJ⟩ := exists_ideal_of_zariski_closed Z hZ
    let I := J.radical
    let _ : I.IsPrime := (PrimeSpectrum.isIrreducible_zeroLocus_iff J).mp (hJ ▸ hirr)
    have hI : PrimeSpectrum.zeroLocus (I : Set (MvPolynomial σ ℂ)) = Z :=
      (PrimeSpectrum.zeroLocus_radical J).trans hJ
    have hPull : closedPoint ⁻¹' Z = MvPolynomial.zeroLocus ℂ I := by
      rw [← hI, closedPoint_preimage_zeroLocus]
    rw [hSpec, hPull]
    refine Set.Subset.antisymm (closure_minimal ?_ (isClosed_affinePolynomial_zeroLocus I)) ?_
    · rw [← hPull]
      exact preimage_mono inter_subset_right
    obtain ⟨r, hrU, hrZ⟩ := he
    obtain ⟨_, ⟨f, rfl⟩, hf, hsub⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hU r hrU
    have hfI : f ∉ I := by
      intro hfI
      have hrI : (I : Set (MvPolynomial σ ℂ)) ⊆ r.asIdeal := by
        rw [← hI, PrimeSpectrum.mem_zeroLocus] at hrZ
        exact hrZ
      exact (PrimeSpectrum.mem_basicOpen f r).mp hf (hrI hfI)
    rw [← closure_prime_zeroLocus_inter_eval_ne_zero I f hfI]
    apply closure_mono
    intro x hx
    refine ⟨hsub ?_, ?_⟩
    · have hx' : x ∈ {x : σ → ℂ | MvPolynomial.eval x f ≠ 0} := hx.2
      rw [← closedPoint_preimage_basicOpen f] at hx'
      exact hx'
    · have hx' := hx.1
      rw [← hPull] at hx'
      exact hx'
  · have hEmpty : U ∩ Z = ∅ := not_nonempty_iff_eq_empty.mp he
    rw [hEmpty, preimage_empty, closure_empty, closure_empty, preimage_empty]

private theorem closure_preimage_locallyClosed
    (S : Set (PrimeSpectrum (MvPolynomial σ ℂ))) (hS : IsLocallyClosed S) :
    closure (closedPoint ⁻¹' S) = closedPoint ⁻¹' closure S := by
  obtain ⟨U, Z, hU, hZ, rfl⟩ := hS
  obtain ⟨C, hC, hClosed, hIrr, hZC⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  have hEq : U ∩ Z = ⋃ T ∈ C, U ∩ T := by
    rw [hZC]
    ext x
    simp only [mem_inter_iff, mem_sUnion, mem_iUnion]
    aesop
  rw [hEq, hC.closure_biUnion]
  simp only [preimage_iUnion, hC.closure_biUnion]
  exact iUnion_congr fun T ↦ iUnion_congr fun hT ↦
    closure_preimage_open_inter_irreducible U T hU (hClosed T hT) (hIrr T hT)

/-- Euclidean closure commutes with pullback from the Zariski closure of a
constructible subset of the affine prime spectrum on its complex closed points. -/
theorem closure_closedPoint_preimage_of_constructible
    (S : Set (PrimeSpectrum (MvPolynomial σ ℂ))) (hS : IsConstructible S) :
    closure (closedPoint ⁻¹' S) = closedPoint ⁻¹' closure S := by
  obtain ⟨T, hT, rfl⟩ := exists_finset_locallyClosed_union_of_isConstructible hS
  rw [T.closure_biUnion]
  simp only [preimage_iUnion, T.closure_biUnion]
  exact iUnion_congr fun s ↦ iUnion_congr fun hs ↦ closure_preimage_locallyClosed s (hT s hs)

/-- On the complex points of a constructible affine set, the zero locus
of the vanishing ideal equals the ordinary closure. -/
theorem zeroLocus_vanishingIdeal_eq_closure_of_constructible_closedPoints
    (S : Set (PrimeSpectrum (MvPolynomial σ ℂ))) (hS : IsConstructible S) :
    MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (closedPoint ⁻¹' S)) =
      closure (closedPoint ⁻¹' S) := by
  obtain ⟨I, hI⟩ := exists_ideal_of_zariski_closed (closure S) isClosed_closure
  have hEq := closure_closedPoint_preimage_of_constructible S hS
  rw [← hI, closedPoint_preimage_zeroLocus] at hEq
  refine Set.Subset.antisymm ?_ ?_
  · rw [hEq]
    apply MvPolynomial.zeroLocus_anti_mono
    intro p hp x hx
    have hmem : x ∈ MvPolynomial.zeroLocus ℂ I := by
      rw [← hEq]
      exact subset_closure hx
    exact hmem p hp
  · apply closure_minimal ?_ (isClosed_affinePolynomial_zeroLocus _)
    intro x hx p hp
    exact hp x hx

end QtSelection.LR.Horn
