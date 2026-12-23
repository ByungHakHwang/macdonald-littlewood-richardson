import QtSelection.Geometry.Character.GraphClosureGlobalSignChartQuotient

/-!
# Native affine coordinates for the restriction of the sign eigensheaves
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QtSelection.Geometry.Canonical
open QtSelection.Geometry.MonomialChart.Atlas
open QtSelection.Geometry.MonomialChart.Representable
open scoped TensorProduct

namespace QtSelection.Geometry.Character

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- The pairs of block permutations that act on the ordered sign charts. -/
abbrev graphSignBlockPerm (_ : Type u) (n m : ℕ) :=
  Equiv.Perm (OrderedLabel.{u} n) × Equiv.Perm (OrderedLabel.{u} m)

/-- The product of the signs of the two block permutations. -/
def graphBlockSign {n m : ℕ} (K : Type u) (g : graphSignBlockPerm K n m) : ℤ :=
  (Equiv.Perm.sign g.1 : ℤ) * (Equiv.Perm.sign g.2 : ℤ)

section Chart

set_option hygiene false
local notation "MatchIdeal" => orderedChartMatchingIdeal K D E L R
local notation "chart" => hilbertChartTriple K D E L R hn hm h
local notation "V" => (chart).opensRange
local notation "InputSign" => graphOrderedInputSignSheaf K hn hm h
local notation "restriction" => graphOrderedSignRestriction K hn hm h
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] {n m : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
  (R : Type u) [CommRing R] [Algebra K R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords E)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
  (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
  [chartOpen : IsOpenImmersion (hilbertChartTriple K D E L R hn hm h)]

local notation "Perms" => graphSignBlockPerm K n m
local notation "χ" => graphBlockSign K (n := n) (m := m)
local notation "ρIn" => (fun g : Perms ↦ graphOrderedInputModuleAction g.1 g.2 K hn hm h)
local notation "ρOut" => (fun g : Perms ↦ graphOrderedMatchingModuleAction g.1 g.2 K hn hm h)

attribute [local instance] QtSelection.Geometry.MonomialChart.Atlas.orderedChartInputCommRing
  QtSelection.Geometry.MonomialChart.Atlas.orderedChartInputAlgebra

/-- The native sign map restricts to the actual quotient map on the
underlying affine sign sections, through the two eigensheaf inclusions. -/
theorem graphOrderedSignRestriction_app_chart_quotient (x : Γ(InputSign, V)) :
    graphOrderedMatchingChartSectionsEquiv K D E L R hn hm h
      ((schemeModuleSignEigensheafι (ρOut) (χ)).app V ((restriction).app V x)) =
    Ideal.Quotient.mk MatchIdeal (graphOrderedInputChartSectionsEquiv K D E L R hn hm h
      ((schemeModuleSignEigensheafι (ρIn) (χ)).app V x)) := by
  rw [← graphOrderedModuleRestriction_chart_quotient]
  apply congrArg (graphOrderedMatchingChartSectionsEquiv K D E L R hn hm h)
  exact congrArg (fun φ : InputSign ⟶ graphOrderedMatchingModule K hn hm h ↦ φ.app V x)
    (graphOrderedSignRestriction_ι K hn hm h)

end Chart
end QtSelection.Geometry.Character
