import QtSelection.Geometry.Character.FiniteFlatPairingFiberwise
import QtSelection.Geometry.Character.HaimanPairingInduction
import QtSelection.Geometry.Character.ProjectivePairingBaseChange

/-!
# Perfect alternation on an actual finite flat ordered Ferrers chart

A full chart pairing follows from perfectness at every rational chart
point. The geometric induction reduces this test to the punctual socle
condition and transfer across the disjoint union of two positive blocks.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open AlgebraicGeometry CategoryTheory
open Column MonomialChart.Atlas MonomialChart.Representable

universe u

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]
variable {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n)

local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing K D

section FlatChart

variable [Module.Flat (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]

/-- On the finite flat reduced ordered chart, rational-point perfectness
implies perfectness of the unique descended alternating functional. -/
theorem reducedOrderedChart_existsUnique_perfect_alternate_of_rationalPointPairings
    (hPoint : ∀ [Algebra (CoordinateRing K (ferrersWords D)) K]
      [IsScalarTower K (CoordinateRing K (ferrersWords D)) K], orderedChartPointAlternationPerfect K D hn) :
    ∃! a : Reduced →ₗ[Chart] Chart,
      a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D ∧
        Function.Bijective (splittingProductPairing a) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let : Module.Finite Chart Reduced := reducedOrderedChartRing_finite K D hn
  let : Algebra.FiniteType K Chart := Algebra.FiniteType.quotient K (equationIdeal K (ferrersWords D))
  obtain ⟨a, ha⟩ := reducedOrderedChart_alternate_descends_charZero K D hn
  have hUnique (b : Reduced →ₗ[Chart] Chart)
      (hb : b.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D) :
      b = a := by
    apply LinearMap.ext
    intro x
    obtain ⟨q, rfl⟩ := orderedChartTautologicalQuotient_surjective K D hn x
    exact (DFunLike.congr_fun hb q).trans (DFunLike.congr_fun ha q).symm
  refine ⟨a, ⟨ha, ?_⟩, fun b hb ↦ hUnique b hb.1⟩
  apply splittingProductPairing_bijective_of_rationalPoints_of_finite_flat (K := K) a
  intro f
  let : Algebra Chart K := f.toRingHom.toAlgebra
  let : IsScalarTower K Chart K :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := Chart) (A := K) fun c ↦ (f.commutes c).symm
  have hp : orderedChartPointAlternationPerfect K D hn := hPoint
  obtain ⟨b, ⟨hb, hPerf⟩, _⟩ := hp
  simpa only [orderedChartFiberAlternate, hUnique b hb] using hPerf

/-- Finite flatness and the two geometric induction premises imply that multiplication followed
by alternation is a perfect pairing on the entire reduced ordered Ferrers chart. -/
theorem reducedOrderedChart_existsUnique_perfect_alternate_of_socle_and_disjointTransfer
    (hSocle : punctualOrderedFiberSocleOne K) (hTransfer : orderedAlternationDisjointTransfer K) :
    ∃! a : Reduced →ₗ[Chart] Chart,
      a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D ∧
        Function.Bijective (splittingProductPairing a) := by
  apply reducedOrderedChart_existsUnique_perfect_alternate_of_rationalPointPairings K D hn
  intro _ _
  exact orderedChartPointAlternationPerfect_of_socle_and_disjointTransfer K hSocle hTransfer D hn

end FlatChart

omit [IsAlgClosed K] in
/-- A flat isospectral Hilbert projection induces flat algebras on all
reduced ordered Ferrers charts. -/
theorem reducedOrderedChartRing_flat_of_isospectralToHilbert_flat [Flat (isospectralToHilbert K hn)] :
    Module.Flat Chart Reduced := by
  have hf : Flat (reducedOrderedChartToChart K D) :=
    MorphismProperty.of_isPullback (P := @Flat) (isospectralChartInclusion_isPullback K hn D) inferInstance
  rw [reducedOrderedChartToChart_eq, Flat.SpecMap_iff] at hf
  exact RingHom.flat_algebraMap_iff.mp hf

/-- Flatness of the actual isospectral Hilbert projection and the geometric
induction premises give perfect alternation on each reduced ordered chart. -/
theorem reducedOrderedChart_existsUnique_perfect_alternate_of_isospectralToHilbert_flat
    [Flat (isospectralToHilbert K hn)]
    (hSocle : punctualOrderedFiberSocleOne K) (hTransfer : orderedAlternationDisjointTransfer K) :
    ∃! a : Reduced →ₗ[Chart] Chart,
      a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D ∧
        Function.Bijective (splittingProductPairing a) := by
  let : Module.Flat Chart Reduced := reducedOrderedChartRing_flat_of_isospectralToHilbert_flat K D hn
  exact reducedOrderedChart_existsUnique_perfect_alternate_of_socle_and_disjointTransfer K D hn hSocle hTransfer

/-- The same descended determinant pairs perfectly after extension to any
coefficient algebra over a finite flat reduced ordered Ferrers chart. -/
theorem reducedOrderedChart_existsUnique_perfect_alternate_baseChange_of_isospectralToHilbert_flat
    [Flat (isospectralToHilbert K hn)]
    (hSocle : punctualOrderedFiberSocleOne K) (hTransfer : orderedAlternationDisjointTransfer K)
    (T : Type*) [CommRing T] [Algebra (CoordinateRing K (ferrersWords D)) T] :
    ∃! a : Reduced →ₗ[Chart] Chart,
      a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D ∧
        Function.Bijective (splittingProductPairing (Module.Dual.baseChange T a)) := by
  let : Module.Flat Chart Reduced := reducedOrderedChartRing_flat_of_isospectralToHilbert_flat K D hn
  let : Module.Finite Chart Reduced := reducedOrderedChartRing_finite K D hn
  let : Algebra.FiniteType K Chart := Algebra.FiniteType.quotient K (equationIdeal K (ferrersWords D))
  let : IsNoetherianRing Chart := Algebra.FiniteType.isNoetherianRing K Chart
  obtain ⟨a, ⟨ha, hPerf⟩, _⟩ :=
    reducedOrderedChart_existsUnique_perfect_alternate_of_isospectralToHilbert_flat K D hn hSocle hTransfer
  refine ⟨a, ⟨ha, splittingProductPairing_bijective_baseChange_of_finite_flat T a hPerf⟩, fun b hb ↦ ?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨q, rfl⟩ := orderedChartTautologicalQuotient_surjective K D hn x
  exact (DFunLike.congr_fun hb.1 q).trans (DFunLike.congr_fun ha q).symm

end QtSelection.Geometry.Character
