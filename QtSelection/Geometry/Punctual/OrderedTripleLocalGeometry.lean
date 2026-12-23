import QtSelection.Algebra.LocalDepthAtPrimeQuotient
import QtSelection.Geometry.Punctual.OrderedTripleRegularity

/-!
# Local Cohen–Macaulayness and disjoint support of each component
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

noncomputable section

set_option quotPrecheck false
set_option hygiene false
local notation "I" => orderedUnionTripleChartIdeal K hn hm h c
local notation "q" => 2 * (n + m)
set_option hygiene true

variable (K : Type u) [Field K] [CharZero K] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
variable {A : Type u} [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
variable (c : Spec (CommRingCat.of A) ⟶ isospectralTriple K hn hm h) [IsOpenImmersion c]

/-- The actual ordered affine quotient is Cohen–Macaulay at all its primes
when the ambient chart is Cohen–Macaulay of the expected dimension. -/
theorem orderedUnionTripleChartQuotient_localDepth_eq_ringKrullDim
    (hDim : ((q + q : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A)
    (hCM : ∀ (P : Ideal A) [P.IsPrime],
      (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime P) (Localization.AtPrime P)) : WithBot ℕ∞) =
        ringKrullDim (Localization.AtPrime P))
    (Q : Ideal (A ⧸ I)) [Q.IsPrime] :
    (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime Q) (Localization.AtPrime Q)) : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime Q) := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let P := Q.comap (Ideal.Quotient.mk I)
  have hIP : I ≤ P := by
    intro r hr
    change Ideal.Quotient.mk I r ∈ Q
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
    exact Q.zero_mem
  exact QtSelection.Algebra.localDepth_atPrime_eq_ringKrullDim_quotient_of_isRegular
    (List.ofFn (orderedUnionTripleChartEquation K hn hm h c)) I
    (orderedUnionTripleChartIdeal_eq_ofList K hn hm h c) Q (hCM P)
    (orderedUnionTripleChartEquation_isRegular_atPrime K hn hm h c hDim hCM P hIP)

/-- The image of an affine irreducible component in the actual ordered triple. -/
def orderedUnionTripleChartComponentMap (P : Ideal A) (hP : I ≤ P) :
    Spec (CommRingCat.of (A ⧸ P)) ⟶ orderedUnionTriple K hn hm h :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hP)) ≫
    (orderedUnionTripleChartSpecIso K hn hm h c).inv ≫
    pullback.snd c (orderedUnionTripleInclusion K hn hm h)

omit [IsDomain A] [Algebra K A] [Algebra.FiniteType K A] [IsOpenImmersion c] in
private theorem orderedUnionTripleChartComponentMap_isInducing [IsOpenImmersion c]
    (P : Ideal A) (hP : I ≤ P) :
    Topology.IsInducing (orderedUnionTripleChartComponentMap K hn hm h c P hP) := by
  let e := orderedUnionTripleChartSpecIso K hn hm h c
  let p := pullback.snd c (orderedUnionTripleInclusion K hn hm h)
  let f := CommRingCat.ofHom (Ideal.Quotient.factor hP)
  have : IsClosedImmersion (Spec.map f) :=
    IsClosedImmersion.spec_of_surjective f (Ideal.Quotient.factor_surjective hP)
  exact p.isOpenEmbedding.isInducing.comp (e.inv.homeomorph.isHomeomorph.isInducing.comp
    (Spec.map f).isClosedEmbedding.isEmbedding.isInducing)

/-- Every affine component of the actual ordered triple meets the open
where the two input subschemes have disjoint support. -/
theorem orderedUnionTripleChartComponent_meetsDisjoint
    (hDim : ringKrullDim A = ((q + q : ℕ) : WithBot ℕ∞))
    (P : Ideal A) (hP : P ∈ (I).minimalPrimes) :
    ∃ x : (Spec (CommRingCat.of (A ⧸ P)) : Scheme),
      ((orderedUnionTripleChartComponentMap K hn hm h c P hP.le ≫
        orderedUnionTripleToAmbient K hn hm h) ≫
        pullback.fst (inputPairToBase K hn hm) (ferrersToBase K h)) x ∈ disjointPairOpen K hn hm := by
  let f := orderedUnionTripleChartComponentMap K hn hm h c P hP.le
  have hBelow : topologicalKrullDim (orderedUnionTripleOverlap K hn hm h) < (q : ℕ) :=
    orderedUnionTripleOverlap_topologicalKrullDim_lt K hn hm h
  have hExpected : topologicalKrullDim (Spec (CommRingCat.of (A ⧸ P))) = (q : ℕ) :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (A ⧸ P)).trans
      (orderedUnionTripleChartIdeal_minimalPrime_quotient_dim K hn hm h c hDim P hP)
  have hMeet : ∃ x : (Spec (CommRingCat.of (A ⧸ P)) : Scheme),
      f x ∉ orderedUnionTripleOverlap K hn hm h := by
    by_contra! hIn
    have hInd := (orderedUnionTripleChartComponentMap_isInducing K hn hm h c P hP.le).codRestrict hIn
    exact hBelow.not_ge (hExpected ▸ hInd.topologicalKrullDim_le)
  obtain ⟨x, hx⟩ := hMeet
  refine ⟨x, ?_⟩
  rw [orderedUnionTripleOverlap_eq_compl_ambientDisjoint] at hx
  simpa [f, Scheme.Hom.comp_apply] using hx

end

end QtSelection.Geometry.MonomialChart.Atlas
