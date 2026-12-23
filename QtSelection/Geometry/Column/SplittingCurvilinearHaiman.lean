import QtSelection.Geometry.Column.SplittingCurvilinearPresentation
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalStabilizerImage
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalVandermonde

/-!
# Alternation and stabilizer invariants on the curvilinear chart
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Column

open MonomialChart MonomialChart.Atlas MonomialChart.Representable

universe u

private abbrev columnIndexAt (_ : Type u) (n : ℕ) : FerrersIndex.{u} n := curvilinearColumnIndex n

variable (S : Type u) [CommRing S] [IsDomain S] {n : ℕ} (hn : 0 < n)

local notation "D" => columnIndexAt S n
local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing S D
local notation "ParameterRing" => CurvilinearOrderedPolynomialRing S n
local notation "Taut" => QuadraticChart.Plane (R := Chart) ⧸ orderedChartTautologicalIdeal S D

include hn in
private theorem chartAlgebraMap_injective : Function.Injective (algebraMap Chart Reduced) := by
  let e : Chart ≃+* ParameterRing := (curvilinearColumnChartRingEquiv S hn).toRingEquiv
  let : _root_.IsReduced Chart := isReduced_of_injective e e.injective
  have h : AlgebraicGeometry.Surjective (reducedOrderedChartToChart S D) :=
    CategoryTheory.MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective)
      (reducedOrderedChartInclusion_isPullback S hn D) inferInstance
  rw [reducedOrderedChartToChart_eq] at h
  have hs : Function.Surjective (PrimeSpectrum.comap (algebraMap Chart Reduced)) := h.surj
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  have hk := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mp hs.denseRange
  rw [nilradical_eq_zero Chart] at hk
  exact le_antisymm hk bot_le

/-- The evaluation determinant on the reduced ordered curvilinear chart has zero
annihilator among scalars from the Hilbert chart. -/
theorem curvilinearReducedChart_vandermonde_faithful :
    Function.Injective (fun r : Chart ↦ r • reducedOrderedChartVandermonde S D hn) := by
  let _ := curvilinearOrderedChartAlgebra S hn
  let e := curvilinearReducedChartPolynomialEquiv S hn
  let F := FractionRing ParameterRing
  let : Algebra Chart F := ((algebraMap ParameterRing F).comp (algebraMap Chart ParameterRing)).toAlgebra
  let f : Reduced →ₐ[Chart] F :=
    { __ := (algebraMap ParameterRing F).comp e.toRingHom
      commutes' := fun c ↦ congrArg (algebraMap ParameterRing F) (e.commutes c) }
  have hd : Function.Injective (reducedOrderedChartFieldPoint S D f) := by
    intro i j hij
    have he := congrArg Prod.snd hij
    change f (curvilinearReducedChartCoordinate S i true) =
      f (curvilinearReducedChartCoordinate S j true) at he
    have h := IsFractionRing.injective ParameterRing F he
    change e (curvilinearReducedChartCoordinate S i true) =
      e (curvilinearReducedChartCoordinate S j true) at h
    change (curvilinearReducedChartPolynomialEquiv S hn) (curvilinearReducedChartCoordinate S i true) =
      (curvilinearReducedChartPolynomialEquiv S hn) (curvilinearReducedChartCoordinate S j true) at h
    rw [curvilinearReducedChartPolynomialEquiv_apply_y S hn,
      curvilinearReducedChartPolynomialEquiv_apply_y S hn] at h
    exact ULift.down_injective (Sum.inr_injective (MvPolynomial.X_injective h))
  have hv : e (reducedOrderedChartVandermonde S D hn) ≠ 0 := by
    intro hz
    apply (reducedOrderedChartVandermonde_ne_zero_iff S D hn f).mpr hd
    change algebraMap ParameterRing F (e (reducedOrderedChartVandermonde S D hn)) = 0
    rw [hz, map_zero]
  intro a b hab
  apply chartAlgebraMap_injective S hn
  apply e.injective
  have h := congrArg e hab
  change e (a • reducedOrderedChartVandermonde S D hn) =
    e (b • reducedOrderedChartVandermonde S D hn) at h
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul] at h
  exact mul_right_cancel₀ hv h

/-- The determinant functional on the labelled tautological quotient descends uniquely
to the reduced ordered curvilinear chart. -/
theorem curvilinearReducedChart_alternate_descends :
    ∃! a : Reduced →ₗ[Chart] Chart,
      a.comp (orderedChartTautologicalQuotientAlgHom S D hn).toLinearMap = orderedChartAlternate S D := by
  obtain ⟨a, ha⟩ := reducedOrderedChart_alternate_descends S D hn
    (curvilinearReducedChart_vandermonde_faithful S hn)
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨q, rfl⟩ := orderedChartTautologicalQuotient_surjective S D hn x
  exact (DFunLike.congr_fun hb q).trans (DFunLike.congr_fun ha q).symm

variable [Algebra ℚ S]

/-- On the curvilinear chart the tautological factor at each label is exactly
the invariant algebra of its label stabilizer. -/
def curvilinearReducedChart_labelEquivStabilizer (i : OrderedLabel.{u} n) :
    Taut ≃ₐ[Chart] reducedOrderedChartStabilizerSubalgebra S D i :=
  reducedOrderedChartLabelEquivStabilizer_of_faithful S D hn i
    (curvilinearReducedChart_vandermonde_faithful S hn)

@[simp]
theorem curvilinearReducedChart_labelEquivStabilizer_apply (i : OrderedLabel.{u} n) (a : Taut) :
    (curvilinearReducedChart_labelEquivStabilizer S hn i a : Reduced) =
      reducedOrderedChartLabelMap S D hn i a := rfl

end QtSelection.Geometry.Column
