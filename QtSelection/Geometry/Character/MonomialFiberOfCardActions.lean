import QtSelection.Geometry.Character.MonomialTripleChartPoint

/-!
# Natural label and scale maps when the fibre cardinality is written differently
-/

noncomputable section

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable
open Column (monomialChartPointOfCard monomialIsospectralFiberRingOfCardEquiv)

universe u


/-- The label bijection induced by a change in the displayed cardinality. -/
def monomialLabelOfCardEquiv {n : ℕ} (D : YoungDiagram) (h : D.card = n) :
    OrderedLabel.{u} n ≃ OrderedLabel.{u} D.card := by
  subst n
  exact Equiv.refl _

variable (K : Type u) [Field K] {n : ℕ} (D : YoungDiagram) (h : D.card = n)

local notation "L" => monomialFerrersIndexOfCard D h
local notation "C" => CoordinateRing K (ferrersWords L)

/-- The coefficient algebra at a monomial point with a prescribed card proof. -/
abbrev monomialChartPointOfCardAlgebra : Algebra C K :=
  (monomialChartPointOfCard K D h).toRingHom.toAlgebra

local instance monomialFibreOfCardPointAlgebraInstance : Algebra C K := monomialChartPointOfCardAlgebra K D h

/-- The monomial coefficient point is fixed by both coordinate weights even
when its degree is written via a specified equality. -/
theorem monomialChartPointOfCard_scaleFixed (a b : Kˣ) : ChartScaleFixed K L K a b := by
  subst n
  exact congrArg AlgHom.toRingHom (monomialChartPoint_comp_chartScale K D a b)

local notation "F" => orderedChartFiberRing K L K
local notation "ofCard" => monomialIsospectralFiberRingOfCardEquiv K D h

/-- The card comparison intertwines native label permutations. -/
theorem monomialFiberOfCardEquiv_relabel (hp : 0 < D.card) (g : Equiv.Perm (OrderedLabel.{u} n)) (x : F) :
    ofCard (orderedChartFiberRelabel K L K g x) =
      monomialIsospectralFiberLabelRepresentation K D hp ((monomialLabelOfCardEquiv D h).permCongr g) (ofCard x) := by
  subst n
  rfl

/-- The card comparison intertwines the isospectral monomial torus action. -/
theorem monomialFiberOfCardEquiv_scale (a b : Kˣ) (hs : ChartScaleFixed K L K a b) (x : F) :
    ofCard (orderedChartFiberScale K L K a b hs x) = monomialIsospectralFiberScale K D a b (ofCard x) := by
  subst n
  rfl

end QtSelection.Geometry.Character
