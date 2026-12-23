import QtSelection.Geometry.MonomialChart.Representable.Transition

/-!
# Triple overlaps of monomial charts

On a triple overlap the two transition determinants are inverted together.
The cyclic composition of the transition homomorphisms is the identity.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Representable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (S : Type*) [CommRing S] (first second third : ι → ℕ × ℕ)

/-- The element cutting out the first chart's common overlap with two other charts. -/
def tripleDeterminant : CoordinateRing S first :=
  overlapDeterminant S first second * overlapDeterminant S first third

abbrev TripleOverlapRing := Localization.Away (tripleDeterminant S first second third)

/-- The universal first-chart point on the triple overlap. -/
def tripleOverlapInclusion : CoordinateRing S first →ₐ[S] TripleOverlapRing S first second third :=
  IsScalarTower.toAlgHom S _ _

private theorem overlapDeterminants_isUnit :
    IsUnit (tripleOverlapInclusion S first second third (overlapDeterminant S first second)) ∧
    IsUnit (tripleOverlapInclusion S first second third (overlapDeterminant S first third)) := by
  have h : IsUnit (tripleOverlapInclusion S first second third
      (overlapDeterminant S first second * overlapDeterminant S first third)) :=
    IsLocalization.Away.algebraMap_isUnit (S := TripleOverlapRing S first second third)
      (tripleDeterminant S first second third)
  rwa [map_mul, (Commute.all _ _).isUnit_mul_iff] at h

/-- Include the common overlap into the overlap of the first and second charts. -/
def firstPairInTriple : OverlapRing S first second →ₐ[S] TripleOverlapRing S first second third :=
  IsLocalization.Away.liftAlgHom (overlapDeterminant S first second)
    (f := tripleOverlapInclusion S first second third)
    (overlapDeterminants_isUnit S first second third).1

/-- Include the common overlap into the overlap of the first and third charts. -/
def secondPairInTriple : OverlapRing S first third →ₐ[S] TripleOverlapRing S first second third :=
  IsLocalization.Away.liftAlgHom (overlapDeterminant S first third)
    (f := tripleOverlapInclusion S first second third)
    (overlapDeterminants_isUnit S first second third).2

theorem firstPairInTriple_comp_inclusion :
    (firstPairInTriple S first second third).comp (overlapInclusion S first second) =
      tripleOverlapInclusion S first second third := by
  apply AlgHom.toRingHom_injective
  exact IsLocalization.Away.lift_comp (S := OverlapRing S first second)
    (g := (tripleOverlapInclusion S first second third).toRingHom)
    (overlapDeterminant S first second) (overlapDeterminants_isUnit S first second third).1

theorem secondPairInTriple_comp_inclusion :
    (secondPairInTriple S first second third).comp (overlapInclusion S first third) =
      tripleOverlapInclusion S first second third := by
  apply AlgHom.toRingHom_injective
  exact IsLocalization.Away.lift_comp (S := OverlapRing S first third)
    (g := (tripleOverlapInclusion S first second third).toRingHom)
    (overlapDeterminant S first third) (overlapDeterminants_isUnit S first second third).2

/-- The common ideal, expressed by a homomorphism from the second chart ring. -/
def secondChartOnTriple : CoordinateRing S second →ₐ[S] TripleOverlapRing S first second third :=
  changeChartPoint S first second (tripleOverlapInclusion S first second third)
    ((overlap_iff _ second).mp (overlapDeterminants_isUnit S first second third).1)

theorem secondChartOnTriple_ideal :
    (homEquivChartIdeal (secondChartOnTriple S first second third)).val =
      (homEquivChartIdeal (tripleOverlapInclusion S first second third)).val :=
  changeChartPoint_ideal _ _ _ _ _

private theorem tripleDeterminant_isUnit :
    IsUnit (secondChartOnTriple S first second third (tripleDeterminant S second third first)) := by
  change IsUnit (secondChartOnTriple S first second third
    (overlapDeterminant S second third * overlapDeterminant S second first))
  rw [map_mul, (Commute.all _ _).isUnit_mul_iff,
    overlap_iff _ third, overlap_iff _ first, secondChartOnTriple_ideal]
  exact ⟨(overlap_iff _ third).mp (overlapDeterminants_isUnit S first second third).2,
    (homEquivChartIdeal (tripleOverlapInclusion S first second third)).prop⟩

/-- The change to the second chart, restricted to the three-way overlap. -/
def tripleChangeChart : TripleOverlapRing S second third first →ₐ[S]
    TripleOverlapRing S first second third :=
  IsLocalization.Away.liftAlgHom (tripleDeterminant S second third first)
    (f := secondChartOnTriple S first second third) (tripleDeterminant_isUnit S first second third)

theorem tripleChangeChart_comp_inclusion :
    (tripleChangeChart S first second third).comp (tripleOverlapInclusion S second third first) =
      secondChartOnTriple S first second third := by
  apply AlgHom.toRingHom_injective
  exact IsLocalization.Away.lift_comp (S := TripleOverlapRing S second third first)
    (g := (secondChartOnTriple S first second third).toRingHom)
    (tripleDeterminant S second third first) (tripleDeterminant_isUnit S first second third)

/-- On the common overlap, changing charts agrees with the transition on the
two-chart overlap. The naturality uses the constant monomial in both charts. -/
theorem tripleChangeChart_comp_secondPair {i j : ι} (hFirst : first i = (0, 0))
    (hSecond : second j = (0, 0)) :
    (tripleChangeChart S first second third).comp (secondPairInTriple S second third first) =
      (firstPairInTriple S first second third).comp (changeOverlapChart S first second) := by
  let a := overlapInclusion S second first
  let f := firstPairInTriple S first second third
  let g := tripleChangeChart S first second third
  have hBase : (g.comp (secondPairInTriple S second third first)).comp a =
      (f.comp (changeOverlapChart S first second)).comp a := by
    apply homEquivChartIdeal.injective
    apply Subtype.ext
    rw [AlgHom.comp_assoc, secondPairInTriple_comp_inclusion,
      tripleChangeChart_comp_inclusion, secondChartOnTriple_ideal,
      AlgHom.comp_assoc, changeOverlapChart_comp_inclusion, homEquivChartIdeal_comp f _ hSecond,
      otherChartOnOverlap_ideal, ← homEquivChartIdeal_comp f _ hFirst,
      firstPairInTriple_comp_inclusion]
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (overlapDeterminant S second first))
  apply RingHom.ext
  intro r
  exact DFunLike.congr_fun hBase r

/-- Going through the three charts returns the same point of the same
principal localization. The three monomial lists contain the monomial one. -/
theorem tripleChangeChart_cocycle {i j k : ι} (hFirst : first i = (0, 0))
    (hSecond : second j = (0, 0)) (hThird : third k = (0, 0)) :
    ((tripleChangeChart S first second third).comp (tripleChangeChart S second third first)).comp
      (tripleChangeChart S third first second) = AlgHom.id S (TripleOverlapRing S first second third) := by
  let a := tripleOverlapInclusion S first second third
  let b := tripleOverlapInclusion S second third first
  let c := tripleOverlapInclusion S third first second
  let f := tripleChangeChart S first second third
  let g := tripleChangeChart S second third first
  let h := tripleChangeChart S third first second
  have hF : f.comp b = secondChartOnTriple S first second third := tripleChangeChart_comp_inclusion _ _ _ _
  have hG : g.comp c = secondChartOnTriple S second third first := tripleChangeChart_comp_inclusion _ _ _ _
  have hH : h.comp a = secondChartOnTriple S third first second := tripleChangeChart_comp_inclusion _ _ _ _
  have hBase : ((f.comp g).comp h).comp a = a := by
    apply homEquivChartIdeal.injective
    apply Subtype.ext
    rw [AlgHom.comp_assoc, hH, homEquivChartIdeal_comp (f.comp g) _ hFirst,
      secondChartOnTriple_ideal, ← homEquivChartIdeal_comp (f.comp g) c hThird,
      AlgHom.comp_assoc, hG, homEquivChartIdeal_comp f _ hThird, secondChartOnTriple_ideal,
      ← homEquivChartIdeal_comp f b hSecond, hF, secondChartOnTriple_ideal]
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (tripleDeterminant S first second third))
  apply RingHom.ext
  intro r
  exact DFunLike.congr_fun hBase r

end QtSelection.Geometry.MonomialChart.Representable
