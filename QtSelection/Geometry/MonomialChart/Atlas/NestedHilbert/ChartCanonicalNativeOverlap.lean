import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalFamilyOverlap
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.CompatibleChartOverlapCoefficients

/-!
# Canonical evaluation on the actual affine Ferrers overlap
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module

namespace QtSelection.Geometry.MonomialChart.Atlas

open NestedCommutator

universe u

set_option quotPrecheck false

variable (S : Type u) [CommRing S] {n : ℕ} (hn : 0 < n)
  (D D' : FerrersIndex.{u} n) (E E' : FerrersIndex.{u} (n + 1))

local notation "hm" => Nat.succ_pos n
local notation "f" => nestedChartOverlapFirstCoeffHom S D E D' E'
local notation "g" => nestedChartOverlapSecondCoeffHom S D E D' E' hn hm
local notation "j₁" => nestedChartToGlobal S D E hn hm
local notation "j₂" => nestedChartToGlobal S D' E' hn hm

attribute [local instance] nestedChartOverlapAlgebra

/-- The two charts of the common affine open give exactly the same nested
family in the actual incidence. -/
theorem nestedChartOverlapClassifying_eq :
    Spec.map (CommRingCat.ofHom (f).toRingHom) ≫ j₁ =
      Spec.map (CommRingCat.ofHom (g).toRingHom) ≫ j₂ := by
  exact (nestedChartOverlapSecondInclusion_comp S D E D' E' hn hm).symm.trans
    (congrArg (· ≫ j₂) (nestedChartOverlapSecondCoeffHom_specMap S D E D' E' hn hm).symm)


variable [Algebra ℚ S]
  (ix ix' : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin (n + 1)))
  (hs : ∀ i, ferrersWords E (ix (some i)) = ferrersWords D i)
  (hs' : ∀ i, ferrersWords E' (ix' (some i)) = ferrersWords D' i)


end QtSelection.Geometry.MonomialChart.Atlas
