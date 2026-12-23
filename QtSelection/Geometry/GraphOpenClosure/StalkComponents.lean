import Mathlib.AlgebraicGeometry.Properties

/-!
# Irreducible components at a domain stalk
-/

open AlgebraicGeometry CategoryTheory Set

namespace QtSelection.Geometry.GraphOpenClosure

private theorem vanishingIdeal_eq_of_mem_component_of_domain_localization
    {R : Type*} [CommRing R] (x : PrimeSpectrum R) {C : Set (PrimeSpectrum R)}
    (hC : C ∈ irreducibleComponents (PrimeSpectrum R)) (hx : x ∈ C)
    (A : Type*) [CommRing A] [Algebra R A] [IsLocalization.AtPrime A x.asIdeal] [IsDomain A] :
    PrimeSpectrum.vanishingIdeal C = (⊥ : Ideal A).under R := by
  let I := PrimeSpectrum.vanishingIdeal C
  have hI : I ∈ minimalPrimes R := by
    apply PrimeSpectrum.vanishingIdeal_mem_minimalPrimes.mpr
    rwa [(isClosed_of_mem_irreducibleComponents C hC).closure_eq]
  have hle : I ≤ x.asIdeal := by
    rw [← PrimeSpectrum.vanishingIdeal_singleton]
    exact PrimeSpectrum.vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr hx)
  have hd : Disjoint (x.asIdeal.primeCompl : Set R) I := by
    refine Set.disjoint_left.mpr fun a ha haI ↦ ?_
    exact (show a ∉ x.asIdeal from ha) (hle haI)
  have hUnder := IsLocalization.under_map_of_isPrime_disjoint x.asIdeal.primeCompl A hI.isPrime hd
  have hMap : I.map (algebraMap R A) ∈ minimalPrimes A := by
    change I.map (algebraMap R A) ∈ (⊥ : Ideal A).minimalPrimes
    rw [← Ideal.map_bot (f := algebraMap R A),
      IsLocalization.minimalPrimes_map x.asIdeal.primeCompl A]
    change (I.map (algebraMap R A)).under R ∈ minimalPrimes R
    rwa [hUnder]
  rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hMap
  exact hUnder.symm.trans (congrArg (Ideal.under R) hMap)

/-- If the stalk at a point is a domain, any two irreducible components
containing that point are equal. -/
theorem component_eq_of_mem_of_stalk_domain {X : Scheme} (x : X)
    [IsDomain (X.presheaf.stalk x)] {C D : Set X}
    (hC : C ∈ irreducibleComponents X) (hD : D ∈ irreducibleComponents X)
    (hxC : x ∈ C) (hxD : x ∈ D) : C = D := by
  wlog hX : ∃ R, X = Spec R
  · obtain ⟨i, y, rfl⟩ := X.affineCover.exists_eq x
    let f := X.affineCover.f i
    let e := (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv.symm
    let hDomain : IsDomain ((X.affineCover.X i).presheaf.stalk y) :=
      Function.Injective.isDomain e e.injective
    have hyC : (C ∩ Set.range f).Nonempty := ⟨f y, hxC, y, rfl⟩
    have hyD : (D ∩ Set.range f).Nonempty := ⟨f y, hxD, y, rfl⟩
    have hPre := this y (preimage_mem_irreducibleComponents hC f.isOpenEmbedding hyC)
      (preimage_mem_irreducibleComponents hD f.isOpenEmbedding hyD) hxC hxD ⟨_, rfl⟩
    calc
      C = closure (f '' f ⁻¹' C) :=
        (closure_image_preimage_of_isPreirreducible f f.isOpenEmbedding.isOpenMap C
          ⟨y, hxC⟩ hC.1.2 (isClosed_of_mem_irreducibleComponents C hC)).symm
      _ = closure (f '' f ⁻¹' D) := by rw [hPre]
      _ = D := closure_image_preimage_of_isPreirreducible f f.isOpenEmbedding.isOpenMap D
        ⟨y, hxD⟩ hD.1.2 (isClosed_of_mem_irreducibleComponents D hD)
  obtain ⟨R, rfl⟩ := hX
  let p : PrimeSpectrum R := x
  let hStalkDomain : IsDomain ((Spec.structureSheaf R).presheaf.stalk p) :=
    inferInstanceAs (IsDomain ((Spec R).presheaf.stalk x))
  let hStalkAlgebra : Algebra R ((Spec.structureSheaf R).presheaf.stalk p) :=
    StructureSheaf.stalkAlgebra R p
  let hStalkLocalization : IsLocalization.AtPrime ((Spec.structureSheaf R).presheaf.stalk p) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R p
  have hEq : PrimeSpectrum.vanishingIdeal C = PrimeSpectrum.vanishingIdeal D :=
    (vanishingIdeal_eq_of_mem_component_of_domain_localization p hC hxC
    ((Spec.structureSheaf R).presheaf.stalk p)).trans
    (vanishingIdeal_eq_of_mem_component_of_domain_localization p hD hxD
      ((Spec.structureSheaf R).presheaf.stalk p)).symm
  have hClosedC : IsClosed (show Set (PrimeSpectrum R) from C) :=
    isClosed_of_mem_irreducibleComponents C hC
  have hClosedD : IsClosed (show Set (PrimeSpectrum R) from D) :=
    isClosed_of_mem_irreducibleComponents D hD
  exact Set.Subset.antisymm (PrimeSpectrum.vanishingIdeal_anti_mono_iff hClosedD |>.mpr hEq.ge)
    (PrimeSpectrum.vanishingIdeal_anti_mono_iff hClosedC |>.mpr hEq.le)

end QtSelection.Geometry.GraphOpenClosure
