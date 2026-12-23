import QtSelection.Algebra.FlatQuasiFiniteDepth
import QtSelection.Geometry.GraphOpenClosure.StandardSmoothAffine
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Regular stalks of smooth schemes over a field

A standard smooth neighborhood is étale over affine space. The étale
localization preserves dimension and extends the maximal ideal, so
regularity of the polynomial local ring ascends to the stalk.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace QtSelection.Geometry

universe u

/-- A flat quasi-finite unramified local extension of a regular local
ring is regular. -/
theorem isRegularLocalRing_of_flat_quasiFinite_formallyUnramified
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [IsRegularLocalRing R]
    [IsLocalRing S] [IsNoetherianRing S] [IsLocalHom (algebraMap R S)]
    [Module.Flat R S] [Algebra.QuasiFinite R S] [Algebra.EssFiniteType R S]
    [Algebra.FormallyUnramified R S] :
    IsRegularLocalRing S := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S),
    QtSelection.Algebra.ringKrullDim_eq_of_flat_quasiFinite (R := R)]
  exact (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr
    (Ideal.spanFinrank_map_le_of_fg (algebraMap R S)
      (maximalIdeal R).fg_of_isNoetherianRing))).trans_eq
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R))

/-- Every prime localization of a standard smooth algebra over a field
is a regular local ring. -/
theorem isRegularLocalRing_atPrime_of_standardSmooth (K : Type u) [Field K]
    {R : Type u} [CommRing R] [Algebra K R] [Algebra.IsStandardSmooth K R]
    (P : Ideal R) [P.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime P) := by
  have hSmooth : (algebraMap K R).IsStandardSmooth :=
    RingHom.isStandardSmooth_algebraMap.mpr inferInstance
  obtain ⟨n, g, _, hEtale⟩ := hSmooth.exists_etale_mvPolynomial
  let A := MvPolynomial (Fin n) K
  let : Algebra A R := g.toAlgebra
  let : Algebra.Etale A R := hEtale
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  let p := P.under A
  let : P.LiesOver p := ⟨rfl⟩
  let B := Localization.AtPrime p
  let C := Localization.AtPrime P
  let : Algebra B C := Localization.AtPrime.algebraOfLiesOver p P
  let : IsScalarTower A B C := inferInstanceAs
    (IsScalarTower A (Localization.AtPrime p) (Localization.AtPrime P))
  have : Module.Flat A C := inferInstance
  have : Module.Flat B C := (Module.flat_iff_of_isLocalization B p.primeCompl C).mpr ‹_›
  have : Algebra.EssFiniteType R C := Algebra.EssFiniteType.of_isLocalization C P.primeCompl
  have : Algebra.EssFiniteType A C := Algebra.EssFiniteType.comp A R C
  have : Algebra.EssFiniteType B C := Algebra.EssFiniteType.of_comp A B C
  have : Algebra.FormallyEtale B C := Algebra.FormallyEtale.localization_base p.primeCompl
  have : Algebra.QuasiFinite A C := inferInstanceAs (Algebra.QuasiFinite A (Localization.AtPrime P))
  have : Algebra.QuasiFinite B C := Algebra.QuasiFinite.of_restrictScalars A B C
  exact isRegularLocalRing_of_flat_quasiFinite_formallyUnramified (R := B)

/-- Smooth schemes over a field have regular local rings at all points. -/
theorem isRegularLocalRing_stalk_of_smooth {K : Type u} [Field K] {X : Scheme.{u}}
    (π : X ⟶ Spec (CommRingCat.of K)) [Smooth π] (x : X) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨R, A, a, hStd, hOpen, _, ⟨y, rfl⟩, _⟩ :=
    exists_standardSmoothAffine_neighborhood π x (by rw [π.smoothLocus_eq_top]; trivial) ⊤ trivial
  let : Algebra K R := A
  let : Algebra.IsStandardSmooth K R := hStd
  let : IsOpenImmersion a := hOpen
  let Q : PrimeSpectrum R := y
  let : IsRegularLocalRing (Localization.AtPrime Q.asIdeal) :=
    isRegularLocalRing_atPrime_of_standardSmooth K Q.asIdeal
  exact IsRegularLocalRing.of_ringEquiv
    ((Spec.stalkIso R Q).symm ≪≫ (asIso (a.stalkMap y)).symm).commRingCatIsoToRingEquiv

end QtSelection.Geometry
