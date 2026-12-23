import QtSelection.Geometry.Character.SmoothClosedImmersionTor

/-!
# Regular equations over a localized smooth affine algebra
-/

noncomputable section

open RingTheory.Sequence

namespace QtSelection.Geometry

universe u

/-- The smooth regular-equations theorem also applies to a prime stalk of
a localization of a finite-type algebra. Only formal smoothness at the
ambient and quotient stalks is required. -/
theorem exists_regular_equations_at_localization_of_smooth_point
    {K A S : Type u} [Field K] [CommRing A] [CommRing S]
    [Algebra K A] [Algebra K S] [Algebra A S] [IsScalarTower K A S] [Algebra.FiniteType K A]
    (M : Submonoid A) [IsLocalization M S] (p : Ideal S) [p.IsPrime] [Algebra.IsSmoothAt K p]
    (I : Ideal (Localization.AtPrime p)) (hI : I ≤ IsLocalRing.maximalIdeal (Localization.AtPrime p))
    [Algebra.FormallySmooth K (Localization.AtPrime p ⧸ I)] :
    ∃ xs : List (Localization.AtPrime p), Ideal.ofList xs = I ∧ IsRegular (Localization.AtPrime p) xs := by
  let T := Localization.AtPrime p
  let q := p.comap (algebraMap A S)
  let _ : q.IsPrime := Ideal.comap_isPrime _ p
  let B := Localization.AtPrime q
  let _ : IsScalarTower K A T := IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq K S T, IsScalarTower.algebraMap_eq A S T,
      IsScalarTower.algebraMap_eq K A S, RingHom.comp_assoc])
  let _ : IsLocalization.AtPrime T q := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M T p
  let e : B ≃ₐ[K] T := (IsLocalization.algEquiv q.primeCompl B T).restrictScalars K
  let _ : Algebra.IsSmoothAt K q := Algebra.FormallySmooth.of_equiv e.symm
  let J := I.comap e.toRingHom
  have hJ : J ≤ IsLocalRing.maximalIdeal B := by
    exact (Ideal.comap_mono hI).trans (le_of_eq (by
      rw [← IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective]
      exact Ideal.comap_map_of_bijective e.toRingHom e.bijective))
  have hMap : J.map e.toRingHom = I := Ideal.map_comap_of_surjective _ e.surjective I
  let _ : Algebra.FormallySmooth K (B ⧸ J) :=
    Algebra.FormallySmooth.of_equiv (Ideal.quotientEquivAlg J I e hMap.symm).symm
  obtain ⟨r, a, _, _, ha, hRegular⟩ :=
    Character.exists_regular_generators_at_smooth_point (K := K) q J hJ
  let xs : List B := List.ofFn fun i : Fin r ↦ algebraMap A B (a i)
  refine ⟨xs.map e, ?_, ?_⟩
  · change Ideal.ofList (xs.map e.toRingHom) = I
    rw [← Ideal.map_ofList, show Ideal.ofList xs = J from ha, hMap]
  · let er := e.toRingEquiv
    have h : IsRegular T (xs.map er) :=
      (er.toAddEquiv.isRegular_congr (List.forall₂_map_right_iff.mpr <|
        List.forall₂_same.mpr fun b _ c ↦ er.map_mul b c)).mp hRegular
    exact h

end QtSelection.Geometry
