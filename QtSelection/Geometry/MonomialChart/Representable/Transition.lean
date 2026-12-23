import QtSelection.Geometry.MonomialChart.Representable.Naturality
import QtSelection.Geometry.MonomialChart.Representable.Overlap

/-!
# Transition isomorphisms of monomial charts

Inverting the transition determinant lets the universal ideal be written in
the other basis. The two changes of coordinates are inverse by uniqueness
of the representing map and the universal property of localization.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Representable

open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (S : Type*) [CommRing S] (first second : ι → ℕ × ℕ)

section ChangesOfBasis

variable {R T : Type*} [CommRing R] [CommRing T] [Algebra S R] [Algebra S T]

/-- Re-express a chart point whose ideal has the second monomial basis. -/
def changeChartPoint (f : CoordinateRing S first →ₐ[S] R)
    (hBasis : HasMonomialBasis second (homEquivChartIdeal f).val) :
    CoordinateRing S second →ₐ[S] R :=
  homEquivChartIdeal.symm ⟨(homEquivChartIdeal f).val, hBasis⟩

theorem changeChartPoint_ideal (f : CoordinateRing S first →ₐ[S] R)
    (hBasis : HasMonomialBasis second (homEquivChartIdeal f).val) :
    (homEquivChartIdeal (changeChartPoint S first second f hBasis)).val =
      (homEquivChartIdeal f).val := by
  rw [changeChartPoint, Equiv.apply_symm_apply]

end ChangesOfBasis

/-- The transition determinant to the original basis is one. -/
theorem overlapDeterminant_self : overlapDeterminant S first first = 1 := by
  let P := pointOfHom (AlgHom.id S (CoordinateRing S first))
  have hId : P.transitionMatrix first = 1 := by
    apply Matrix.ext
    intro i j
    change (((P.x ^ (first j).1 * P.y ^ (first j).2) *ᵥ P.vector) i) = _
    rw [P.word_eq j]
    simp [Matrix.one_apply, Pi.single_apply]
  change (P.transitionMatrix first).det = 1
  rw [hId, Matrix.det_one]

/-- The coordinate ring of the overlap, initially written in the first chart. -/
abbrev OverlapRing := Localization.Away (overlapDeterminant S first second)

/-- The universal first-chart point on the overlap. -/
def overlapInclusion : CoordinateRing S first →ₐ[S] OverlapRing S first second :=
  IsScalarTower.toAlgHom S _ _

private def universalOverlapIdeal : ChartIdeal (OverlapRing S first second) first :=
  homEquivChartIdeal (overlapInclusion S first second)

/-- Represent the universal overlap ideal using the second chart. -/
def otherChartOnOverlap : CoordinateRing S second →ₐ[S] OverlapRing S first second :=
  changeChartPoint S first second (overlapInclusion S first second)
    ((overlap_iff (overlapInclusion S first second) second).mp
      (IsLocalization.Away.algebraMap_isUnit (S := OverlapRing S first second)
        (overlapDeterminant S first second)))

theorem otherChartOnOverlap_ideal :
    (homEquivChartIdeal (otherChartOnOverlap S first second)).val =
      (homEquivChartIdeal (overlapInclusion S first second)).val :=
  changeChartPoint_ideal _ _ _ _ _

private theorem otherChartOnOverlap_isUnit :
    IsUnit (otherChartOnOverlap S first second (overlapDeterminant S second first)) := by
  apply (overlap_iff (otherChartOnOverlap S first second) first).mpr
  rw [otherChartOnOverlap_ideal]
  exact (universalOverlapIdeal S first second).prop

/-- The second chart coordinates extend to the localization at its own
transition determinant. -/
def changeOverlapChart : OverlapRing S second first →ₐ[S] OverlapRing S first second :=
  IsLocalization.Away.liftAlgHom (overlapDeterminant S second first)
    (f := otherChartOnOverlap S first second) (otherChartOnOverlap_isUnit S first second)

theorem changeOverlapChart_comp_inclusion :
    (changeOverlapChart S first second).comp (overlapInclusion S second first) =
      otherChartOnOverlap S first second := by
  apply AlgHom.toRingHom_injective
  exact IsLocalization.Away.lift_comp (S := OverlapRing S second first)
    (g := (otherChartOnOverlap S first second).toRingHom)
    (overlapDeterminant S second first) (otherChartOnOverlap_isUnit S first second)

@[simp] theorem changeOverlapChart_self : changeOverlapChart S first first = AlgHom.id S _ := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (overlapDeterminant S first first))
  have hSelf : otherChartOnOverlap S first first = overlapInclusion S first first := by
    apply homEquivChartIdeal.injective
    apply Subtype.ext
    exact otherChartOnOverlap_ideal S first first
  apply RingHom.ext
  intro r
  exact DFunLike.congr_fun ((changeOverlapChart_comp_inclusion S first first).trans hSelf) r

end QtSelection.Geometry.MonomialChart.Representable
