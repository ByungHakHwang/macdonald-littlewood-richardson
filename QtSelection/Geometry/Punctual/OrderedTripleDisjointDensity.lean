import QtSelection.Algebra.CohenMacaulayAssociated
import QtSelection.Geometry.Punctual.OrderedTripleFlatRegularity

/-!
# Schematic density of the disjoint-input open on affine ordered charts
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

noncomputable section

set_option quotPrecheck false
set_option hygiene false
local notation "I" => orderedUnionTripleChartIdeal K hn hm h c
set_option hygiene true

variable (K : Type u) [Field K] [CharZero K] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

/-- The open of the actual ordered triple with disjoint input supports. -/
abbrev orderedUnionTripleDisjointInputOpen : (orderedUnionTriple K hn hm h).Opens :=
  (orderedUnionTripleToAmbient K hn hm h ≫
    pullback.fst (inputPairToBase K hn hm) (ferrersToBase K h)) ⁻¹ᵁ disjointPairOpen K hn hm

variable [IsAlgClosed K]
variable {A : Type u} [CommRing A] [Nontrivial A]
variable (c : Spec (CommRingCat.of A) ⟶ isospectralTriple K hn hm h) [IsOpenImmersion c]

/-- The affine ordered quotient maps to the actual ordered triple. -/
abbrev orderedUnionTripleChartQuotientMap :
    Spec (CommRingCat.of (A ⧸ I)) ⟶ orderedUnionTriple K hn hm h :=
  (orderedUnionTripleChartSpecIso K hn hm h c).inv ≫
    pullback.snd c (orderedUnionTripleInclusion K hn hm h)

/-- Each generic point of the ordered affine quotient lies in the
disjoint-input open under the actual chart map. -/
theorem orderedUnionTripleChartQuotient_generic_mem_disjoint
    (Q : PrimeSpectrum (A ⧸ I)) (hQ : Q.asIdeal ∈ minimalPrimes (A ⧸ I)) :
    orderedUnionTripleChartQuotientMap K hn hm h c Q ∈
      orderedUnionTripleDisjointInputOpen K hn hm h := by
  let : Q.asIdeal.IsPrime := Q.isPrime
  let P := Q.asIdeal.comap (Ideal.Quotient.mk I)
  have hP : P ∈ (I).minimalPrimes := by
    have hMin := Ideal.minimalPrimes_comap_of_surjective (f := Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective hQ
    rwa [← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at hMin
  let : P.IsPrime := hP.isPrime
  let g := orderedUnionTripleChartComponentMap K hn hm h c P hP.le
  let z : (Spec (CommRingCat.of (A ⧸ P)) : Scheme) := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨y, hy⟩ := orderedUnionTripleChartComponent_meetsDisjoint_actual K hn hm h c P hP
  have hOpen : IsOpen (orderedUnionTripleDisjointInputOpen K hn hm h :
      Set (orderedUnionTriple K hn hm h)) := (orderedUnionTripleDisjointInputOpen K hn hm h).isOpen
  have hy' : g y ∈ orderedUnionTripleDisjointInputOpen K hn hm h := by
    simpa [g, Scheme.Hom.comp_apply] using hy
  have hSpec : z ⤳ y := (PrimeSpectrum.le_iff_specializes z y).mp bot_le
  have hz : g z ∈ orderedUnionTripleDisjointInputOpen K hn hm h :=
    (hSpec.map g.continuous).mem_open hOpen hy'
  have hQeq : Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hP.le)) z = Q := by
    apply PrimeSpectrum.ext
    change (⊥ : Ideal (A ⧸ P)).comap (Ideal.Quotient.factor hP.le) = Q.asIdeal
    apply Ideal.comap_injective_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    rw [Ideal.comap_comap]
    change RingHom.ker (Ideal.Quotient.mk P) = P
    exact Ideal.mk_ker
  have hg : g z = orderedUnionTripleChartQuotientMap K hn hm h c
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hP.le)) z) := rfl
  rw [hg, hQeq] at hz
  exact hz

/-- A function on the ordered affine quotient is zero if its germs on
the disjoint-input open vanish and the three isospectral projections are flat. -/
theorem orderedUnionTripleChartQuotient_eq_zero_of_disjoint_germs
    [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
    [Flat (isospectralToHilbert K h)] (x : A ⧸ I)
    (hx : ∀ Q : PrimeSpectrum (A ⧸ I),
      orderedUnionTripleChartQuotientMap K hn hm h c Q ∈
          orderedUnionTripleDisjointInputOpen K hn hm h →
      algebraMap (A ⧸ I) (Localization.AtPrime Q.asIdeal) x = 0) :
    x = 0 := by
  let : Algebra K A := isospectralTripleAffineChartAlgebra K hn hm h c
  let : Algebra.FiniteType K A := isospectralTripleAffineChart_finiteType K hn hm h c
  let : IsNoetherianRing (A ⧸ I) := Algebra.FiniteType.isNoetherianRing K (A ⧸ I)
  have hAss := QtSelection.Algebra.associatedPrimes_subset_minimalPrimes_of_localDepth_eq_krullDim
    (orderedUnionTripleChartQuotient_localDepth_eq_ringKrullDim_of_flat_projections K hn hm h c)
  by_contra hnz
  obtain ⟨P, hP, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing (A ⧸ I) x hnz
  let Q : PrimeSpectrum (A ⧸ I) := ⟨P, hP.isPrime⟩
  let : Q.asIdeal.IsPrime := Q.isPrime
  have hQ : Q.asIdeal ∈ minimalPrimes (A ⧸ I) := hAss hP
  have hZero := hx Q (orderedUnionTripleChartQuotient_generic_mem_disjoint K hn hm h c Q hQ)
  obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff Q.asIdeal.primeCompl
    (Localization.AtPrime Q.asIdeal) x).mp hZero
  apply (show (s : A ⧸ I) ∉ Q.asIdeal from s.2)
  apply hle
  simpa only [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul] using hs

end

end QtSelection.Geometry.MonomialChart.Atlas
