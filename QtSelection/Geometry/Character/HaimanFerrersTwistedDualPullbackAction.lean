import QtSelection.Geometry.Character.HaimanFerrersTwistedDualPullback
import QtSelection.Geometry.Canonical.SchemeModuleTwistedDualPullbackTransport

/-!
# Ordered scalar action under the localized Haiman twisted-dual pullback
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Character

open Canonical Cohomology MonomialChart.Atlas MonomialChart.Representable

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "T" => Localization J
local notation "Z" => orderedNestedFirstScheme K k
local notation "Y'" => haimanFerrersOrdered K E (T)
local notation "a" => orderedNestedFirstToNested K k
local notation "a'" => haimanFerrersToOrdinary K E (T)
local notation "O[" X "]" => structureModule (X)
local notation "W" => nestedHilbertCanonicalSheaf K (k + 1)
local notation "W'" => haimanFerrersOrdinaryCanonicalSheaf K E J
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] {k : ℕ} (E : FerrersIndex.{u} ((k + 1) + 1))
  (J : Submonoid (CoordinateRing K (ferrersWords E)))
  [IsAlgClosed K] [Flat (isospectralToHilbert K (Nat.succ_pos k))]

/-- The old ordered scalar acts by precomposition on the ordinary nested twisted dual. -/
def orderedNestedTwistedDualScalar (r : Γ(Z, ⊤)) :
    orderedNestedTwistedDualSheaf K k ⟶ orderedNestedTwistedDualSheaf K k :=
  schemeModuleTwistedDualPrecomp (W)
    ((Scheme.Modules.pushforward (a)).map (schemeModuleGlobalScalar (O[Z]) r))

/-- Every ordered scalar on the localized scheme acts by precomposition on
the localized twisted dual. -/
def haimanFerrersTwistedDualScalar (r : Γ(Y', ⊤)) :
    haimanFerrersOrdinaryTwistedDualSheaf K E J ⟶ haimanFerrersOrdinaryTwistedDualSheaf K E J :=
  schemeModuleTwistedDualPrecomp (W')
    ((Scheme.Modules.pushforward (a')).map (schemeModuleGlobalScalar (O[Y']) r))

end QtSelection.Geometry.Character
