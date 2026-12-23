import QtSelection.Geometry.Canonical.SchemeStalkCotangentRank
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalStalk

/-!
# Absolute cotangent rank of the ordinary consecutive nested Hilbert scheme
-/

noncomputable section

open AlgebraicGeometry CategoryTheory KaehlerDifferential

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u


variable (K : Type u) [Field K] [Algebra ℚ K] {n : ℕ}
  (hn : 0 < n)

local notation "N" => nestedHilbertScheme K n (n + 1)
local notation "p" => nestedHilbertToBase K n (n + 1)

include hn in
/-- The absolute cotangent rank of every ordinary nested stalk is twice
the length of the larger family. -/
theorem nestedHilbertAbsoluteStalkKaehler_finrank (x : N) :
    let S := (N).presheaf.stalk x
    letI : Algebra K S := (structureStalkMap (p) x).hom.toAlgebra
    Module.finrank S Ω[S⁄K] = 2 * (n + 1) := by
  obtain ⟨D, E, _, hDE, _, y, hy⟩ := exists_compatibleNestedChart_at K hn x
  let A := nestedChartRing K D E
  let f := nestedChartToGlobal K D E hn (Nat.succ_pos n)
  change f y = x at hy
  subst x
  let : Algebra.FormallySmooth K A := nestedChart_formallySmooth_of_compatible K hn D E hDE
  let : Algebra.FinitePresentation K A := nestedChartRing_finitePresentation K D E
  have hf : f ≫ (p) = Spec.algebraMap K A := nestedChartToGlobal_over_base K D E hn (Nat.succ_pos n)
  obtain ⟨ix, hs, _⟩ := exists_ferrersWords_optionEquiv D E hDE
  exact (structureStalk_affineKaehler_finrank (p) f hf y).trans
    (chartKaehler_rankAtStalk K D E hDE ix hs hn y)

include hn in
/-- The rank formula in terms of the structural morphism. -/
theorem nestedHilbertStructureStalkCotangentRank (x : N) :
    structureStalkCotangentRank (p) x = 2 * (n + 1) :=
  nestedHilbertAbsoluteStalkKaehler_finrank K hn x

end QtSelection.Geometry.MonomialChart.Atlas
