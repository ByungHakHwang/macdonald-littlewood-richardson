import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualOverlapCanonicalCoordinates
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.NestedCanonicalResidualOverlapComparison

/-!
# Transition for the actual canonical sections on a Ferrers overlap
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Representable QuadraticChart

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1900000

variable (K : Type u) [Field K] [Algebra ℚ K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  (D' : FerrersIndex.{u} (k + 1)) (E' : FerrersIndex.{u} ((k + 1) + 1))

local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "R" => nestedChartRing K D E
local notation "T" => nestedChartOverlapRing K D E D' E'
local notation "j" => nestedChartToGlobal K D E hn hm
local notation "j'" => nestedChartToGlobal K D' E' hn hm
local notation "V" => (j).opensRange ⊓ (j').opensRange
local notation "ω" => nestedHilbertCanonicalSheaf K (k + 1)
local notation "f" => nestedChartOverlapFirstCoeffHom K D E D' E'
local notation "g" => nestedChartOverlapSecondCoeffHom K D E D' E' hn hm
local notation "q₁" => Spec.map (CommRingCat.ofHom (f).toRingHom) ≫ (j)
local notation "q₂" => Spec.map (CommRingCat.ofHom (g).toRingHom) ≫ (j')
local notation "h₁" => orderedCanonicalDualOverlapFirstCanonical_opensRange K k D E D' E'
local notation "hfg" => @id ((q₁) = (q₂))
  (nestedChartOverlapClassifying_eq K (n := k + 1) hn D D' E E')
local notation "hF" => (nestedChartOverlapCoeffHom_formallyEtale K D E D' E' hn hm).1
local notation "hG" => (nestedChartOverlapCoeffHom_formallyEtale K D E D' E' hn hm).2
local notation "L" => nestedChartResidualModuleAt K T (q₁)
local notation "q₀" => Spec.algebraMap R T ≫ (j)
local notation "h₀" => nestedChartOverlap_opensRange K D E D' E' hn hm
local notation "h₂" => orderedCanonicalDualOverlapSecond_opensRange K k D E D' E'

attribute [local instance] nestedChartOverlapAlgebra

attribute [local instance] orderedCanonicalDualOverlapFirstSpecOpen
  orderedCanonicalDualOverlapSecondSpecOpen orderedCanonicalDualOverlapLocalizationOpen

variable (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (ix : Option (ULift.{u} (Fin (k + 1))) ≃ ULift.{u} (Fin ((k + 1) + 1)))
  (hs : ∀ t : ULift.{u} (Fin (k + 1)), ferrersWords E (ix (some t)) = ferrersWords D t)


variable (hDE' : D'.down.val.cells ⊆ E'.down.val.cells)
  (ix' : Option (ULift.{u} (Fin (k + 1))) ≃ ULift.{u} (Fin ((k + 1) + 1)))
  (hs' : ∀ t : ULift.{u} (Fin (k + 1)), ferrersWords E' (ix' (some t)) = ferrersWords D' t)


-- Elaborate the specialized type once, from the generic comparison.

set_option linter.defProp false in

include hDE ix hs hDE' ix' hs' in

/-- The first and second canonical coordinates of an actual ambient section
have the same evaluation on the corresponding residual vectors. -/
def orderedCanonicalDualOverlapCanonicalSectionIso_hom_second (x : Γ(ω, V)) (y : L) :=
  nestedCanonicalResidualSectionIsoViaEqualPoint_hom_same_value_on_charts K T
    (n := k + 1) hn D D' E E' (f) (g) (hF) (hG)
    hDE hDE' ix ix' hs hs' (q₀)
    (orderedCanonicalDualOverlapFirstPoint_eq K k D E D' E') (hfg)
    (V) (h₀) (h₁) (h₂) x y

end QtSelection.Geometry.MonomialChart.Atlas
