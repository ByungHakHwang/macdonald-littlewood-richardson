import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalStabilizerImage
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalRadicalKernel
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalFiberKernel

/-!
# Reduced tautological algebra and stabilizer invariants

The labelled map has nilradical kernel. Over a rational base, its range is
the full stabilizer invariant algebra. Together these identify the reduced
tautological algebra with the invariants, compatibly with base change.
-/

universe u

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "ChartRing" => CoordinateRing S (ferrersWords D)
local notation "TautRing" => Plane (R := ChartRing) ⧸ orderedChartTautologicalIdeal S D
local notation "ReducedTautRing" => TautRing ⧸ nilradical TautRing
local notation "ReducedRing" => reducedOrderedChartRing S D

/-- The labelled map into the stabilizer invariants has nilradical kernel. -/
theorem reducedOrderedChartLabelToStabilizer_ker_eq_nilradical (hn : 0 < n)
    (i : OrderedLabel.{u} n) :
    RingHom.ker (reducedOrderedChartLabelToStabilizer S D hn i).toRingHom = nilradical TautRing := by
  calc
    _ = RingHom.ker (reducedOrderedChartLabelMap S D hn i).toRingHom := by
      ext a
      change reducedOrderedChartLabelToStabilizer S D hn i a = 0 ↔
        reducedOrderedChartLabelMap S D hn i a = 0
      exact ⟨congrArg Subtype.val, fun h ↦ Subtype.ext h⟩
    _ = _ := reducedOrderedChartLabelMap_ker_eq_nilradical S D hn i

/-- A labelled tautological map is injective exactly when its tautological algebra is reduced. -/
theorem reducedOrderedChartLabelMap_injective_iff (hn : 0 < n) (i : OrderedLabel.{u} n) :
    Function.Injective (reducedOrderedChartLabelMap S D hn i) ↔ IsReduced TautRing := by
  change Function.Injective (reducedOrderedChartLabelMap S D hn i).toRingHom ↔ _
  rw [RingHom.injective_iff_ker_eq_bot, reducedOrderedChartLabelMap_ker_eq_nilradical,
    nilradical_eq_bot_iff]

variable [Algebra ℚ S]

/-- The stabilizer invariants of a reduced ordered chart are the reduction of the
labelled tautological algebra. -/
def reducedOrderedChartReducedLabelEquivStabilizer (hn : 0 < n) (i : OrderedLabel.{u} n) :
    ReducedTautRing ≃ₐ[ChartRing] reducedOrderedChartStabilizerSubalgebra S D i :=
  (Ideal.quotientEquivAlgOfEq ChartRing (reducedOrderedChartLabelToStabilizer_ker_eq_nilradical S D hn i).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := reducedOrderedChartLabelToStabilizer S D hn i)
      (reducedOrderedChartLabelToStabilizer_surjective S D hn i))

@[simp]
theorem coe_reducedOrderedChartReducedLabelEquivStabilizer_mk (hn : 0 < n)
    (i : OrderedLabel.{u} n) (a : TautRing) :
    (reducedOrderedChartReducedLabelEquivStabilizer S D hn i (Ideal.Quotient.mk _ a) : ReducedRing) =
      reducedOrderedChartLabelMap S D hn i a := by
  let f := reducedOrderedChartLabelToStabilizer S D hn i
  let h : nilradical TautRing = RingHom.ker f :=
    (reducedOrderedChartLabelToStabilizer_ker_eq_nilradical S D hn i).symm
  let hs := reducedOrderedChartLabelToStabilizer_surjective S D hn i
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := f) hs
  calc
    _ = (e (Ideal.quotientEquivAlgOfEq ChartRing h (Ideal.Quotient.mk _ a)) : ReducedRing) := rfl
    _ = (e (Ideal.Quotient.mk _ a) : ReducedRing) :=
      congrArg (fun z ↦ (e z : ReducedRing)) (Ideal.quotientEquivAlgOfEq_mk ChartRing h a)
    _ = _ := congrArg Subtype.val (Ideal.quotientKerAlgEquivOfSurjective_mk hs a)

/-- If the tautological algebra is reduced, the label map itself identifies it with the
stabilizer invariants. -/
def reducedOrderedChartLabelEquivStabilizer_of_reduced [IsReduced TautRing]
    (hn : 0 < n) (i : OrderedLabel.{u} n) :
    TautRing ≃ₐ[ChartRing] reducedOrderedChartStabilizerSubalgebra S D i :=
  AlgEquiv.ofBijective (reducedOrderedChartLabelToStabilizer S D hn i)
    ⟨fun _ _ h ↦ (reducedOrderedChartLabelMap_injective_iff S D hn i).mpr inferInstance
      (congrArg Subtype.val h), reducedOrderedChartLabelToStabilizer_surjective S D hn i⟩

/-- Reducedness of the tautological algebra gives a split injection into the ordered
chart by averaging over the label stabilizer. -/
theorem reducedOrderedChart_labelMap_split_of_reduced [IsReduced TautRing]
    (hn : 0 < n) (i : OrderedLabel.{u} n) :
    ∃ s : ReducedRing →ₗ[ChartRing] TautRing,
      Function.LeftInverse s (reducedOrderedChartLabelMap S D hn i) := by
  let e := reducedOrderedChartLabelEquivStabilizer_of_reduced S D hn i
  let avg := reducedOrderedChartStabilizerAverage S D hn i
  refine ⟨e.symm.toLinearMap.comp avg, fun a ↦ ?_⟩
  calc
    _ = e.symm (avg (e a : ReducedRing)) := rfl
    _ = e.symm (e a) := congrArg e.symm (reducedOrderedChartStabilizerAverage_leftInverse S D hn i (e a))
    _ = a := e.symm_apply_apply a

/-- When the universal tautological algebra is reduced, evaluation at any label after
base change has exactly the specialized tautological ideal as its kernel. -/
theorem orderedChartFiberLabelEval_ker_of_reduced [IsReduced TautRing]
    (T : Type u) [CommRing T] [Algebra S T] [Algebra ChartRing T] [IsScalarTower S ChartRing T]
    (hn : 0 < n) (i : OrderedLabel.{u} n) :
    RingHom.ker (orderedChartFiberLabelEval S D T i).toRingHom =
      (homEquivChartIdeal (IsScalarTower.toAlgHom S ChartRing T)).val := by
  obtain ⟨s, hs⟩ := reducedOrderedChart_labelMap_split_of_reduced S D hn i
  have hinj : Function.Injective (reducedOrderedChartLabelMapBaseChange S D T hn i) :=
    tensorProduct_map_injective_of_leftInverse T (reducedOrderedChartLabelMap S D hn i) s hs
  exact Ideal.ext (orderedChartFiberLabelEval_eq_zero_iff_mem_of_injective S D T hn i hinj)

end QtSelection.Geometry.MonomialChart.Atlas
