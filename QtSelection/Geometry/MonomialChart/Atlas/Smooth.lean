import QtSelection.Algebra.LocalizationInstancePriority
import QtSelection.Algebra.SmoothReduced
import QtSelection.Geometry.MonomialChart.Atlas.HilbertProperties
import QtSelection.Geometry.MonomialTangent.TraceBridge.ChartLiftSmooth
import QtSelection.Geometry.MonomialTangent.TraceBridge.MomentCorrectionRing
import QtSelection.Geometry.MonomialTangent.TraceBridge.SquareZeroCorrection
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Smoothness of the plane Hilbert scheme over a rational base

A square-zero defect in a lifted commuting pair satisfies the word trace
tests. The cyclic correction theorem removes the defect, and a change
back to the lifted cyclic word frame gives a lift of the actual chart point.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Matrix

namespace QtSelection.Geometry.MonomialChart

open TraceBridge

namespace Representable

universe u v

variable (S : Type u) [CommRing S] [Algebra ℚ S]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- Every monomial chart ring over a rational coefficient algebra has the
square-zero lifting property. -/
theorem coordinateRing_formallySmooth (E : ι → ℕ × ℕ) :
    Algebra.FormallySmooth S (CoordinateRing S E) := by
  apply formallySmooth_coordinateRing_of_commuting_lifts E
  intro R _ _ I hI g
  let f := Ideal.Quotient.mk I
  let P := pointOfHom g
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hSq (a b : R) (ha : f a = 0) (hb : f b = 0) : a * b = 0 := by
    have h : a * b ∈ I ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp ha)
        (Ideal.Quotient.eq_zero_iff_mem.mp hb)
    rwa [hI, Ideal.mem_bot] at h
  have hUnit (b : ℕ) : IsUnit (b + 1 : R) := by
    let c := (algebraMap S R).comp (algebraMap ℚ S)
    have h : IsUnit (b + 1 : ℚ) := isUnit_iff_ne_zero.mpr (by positivity)
    simpa only [map_add, map_natCast, map_one] using h.map c
  choose x hx using (fun i j : ι ↦ hf (P.x i j))
  choose y hy using (fun i j : ι ↦ hf (P.y i j))
  choose v hv using (fun i : ι ↦ hf (P.vector i))
  let X := Matrix.of x
  let Y := Matrix.of y
  have hX : X.map f = P.x := Matrix.ext fun i j ↦ hx i j
  have hY : Y.map f = P.y := Matrix.ext fun i j ↦ hy i j
  have hv' : f ∘ v = P.vector := funext hv
  have hXY : Commute (X.map f) (Y.map f) := by rw [hX, hY]; exact P.commute
  have hBasis (i : ι) :
      ((X.map f) ^ (E i).1 * (Y.map f) ^ (E i).2) *ᵥ (f ∘ v) = Pi.single i 1 := by
    rw [hX, hY, hv']
    exact P.word_eq i
  have hRange := range_commutatorLinearization_eq_ker_wordTraceTest
    (X.map f) (Y.map f) hXY E (f ∘ v) hBasis
  obtain ⟨X', Y', hX', hY', hCommute⟩ :=
    exists_commuting_lifts_of_range_eq f hf hSq hUnit X Y hXY E v hBasis hRange
  exact ⟨X', Y', hX'.trans hX, hY'.trans hY, hCommute⟩

/-- The chart ring is finitely presented and formally smooth over its
rational coefficient algebra. -/
instance coordinateRing_smooth (E : ι → ℕ × ℕ) :
    Algebra.Smooth S (CoordinateRing S E) :=
  ⟨coordinateRing_formallySmooth S E, coordinateRing_finitePresentation S E⟩

/-- Smooth chart rings over rational coefficient domains are reduced. -/
instance coordinateRing_isReduced [IsDomain S] (E : ι → ℕ × ℕ) :
    _root_.IsReduced (CoordinateRing S E) := isReduced_of_smooth S _

end Representable

namespace Atlas

open Representable

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S]

instance chartToBase_smooth {ι : Type u} [Fintype ι] [DecidableEq ι] (E : ι → ℕ × ℕ) :
    Smooth (chartToBase S E) := by
  rw [chartToBase, HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth.{u})]
  change (algebraMap S (CoordinateRing S E)).Smooth
  exact RingHom.smooth_algebraMap.mpr (coordinateRing_smooth S E)

/-- The Ferrers atlas is smooth over a rational coefficient algebra. -/
instance ferrersToBase_smooth {n : ℕ} (hn : 0 < n) : Smooth (ferrersToBase S hn) := by
  let D := glueData S ferrersWords (ferrersWords_hasOne hn)
  let : ∀ i, IsAffine (D.openCover.X i) := fun i ↦
    inferInstanceAs (IsAffine (chart S (ferrersWords i)))
  apply HasRingHomProperty.of_source_openCover (P := @AlgebraicGeometry.Smooth.{u})
    (f := ferrersToBase S hn) D.openCover
  intro j
  change FerrersIndex.{u} n at j
  have hChart : Smooth (D.openCover.f j ≫ ferrersToBase S hn) := by
    change Smooth (chartInGlued S ferrersWords (ferrersWords_hasOne hn) j ≫
      gluedToBase S ferrersWords (ferrersWords_hasOne hn))
    rw [chartInGlued_comp_gluedToBase]
    exact chartToBase_smooth S (ferrersWords j)
  let : IsAffine (D.openCover.X j) := inferInstanceAs (IsAffine (chart S (ferrersWords j)))
  exact (HasRingHomProperty.iff_of_isAffine (P := @AlgebraicGeometry.Smooth.{u})
    (f := D.openCover.f j ≫ ferrersToBase S hn)).mp hChart

/-- The actual Hilbert scheme of finite subschemes of the plane is smooth
over every rational coefficient algebra. -/
instance hilbertToBase_smooth (n : ℕ) : Smooth (hilbertToBase S n) := by
  cases n with
  | zero =>
    change Smooth (𝟙 (Spec (CommRingCat.of S)))
    infer_instance
  | succ n => exact ferrersToBase_smooth S (Nat.succ_pos n)

instance ferrersScheme_isReduced [IsDomain S] {n : ℕ} (hn : 0 < n) :
    AlgebraicGeometry.IsReduced (ferrersScheme S hn) := by
  let D := glueData S ferrersWords (ferrersWords_hasOne hn)
  let : ∀ i, AlgebraicGeometry.IsReduced (D.openCover.X i) := fun i ↦
    inferInstanceAs (AlgebraicGeometry.IsReduced (chart S (ferrersWords i)))
  exact AlgebraicGeometry.IsReduced.of_openCover _ D.openCover

instance hilbertScheme_isReduced [IsDomain S] (n : ℕ) :
    AlgebraicGeometry.IsReduced (hilbertScheme S n) := by
  cases n with
  | zero =>
    change AlgebraicGeometry.IsReduced (Spec (CommRingCat.of S))
    infer_instance
  | succ n => exact ferrersScheme_isReduced S (Nat.succ_pos n)

end Atlas
end QtSelection.Geometry.MonomialChart
