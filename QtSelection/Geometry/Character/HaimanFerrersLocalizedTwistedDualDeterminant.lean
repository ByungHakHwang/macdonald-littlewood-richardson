import QtSelection.Geometry.Character.HaimanFerrersDeterminantDirectImagePullbackNaturality
import QtSelection.Geometry.Character.HaimanFerrersTwistedDualScalarExtension

/-!
# Transport of the nested determinant comparison to the Haiman localization
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Character

open Canonical Cohomology MonomialChart.Atlas MonomialChart.Representable

universe u

set_option quotPrecheck false

set_option hygiene false
local notation "A" => CoordinateRing K (ferrersWords E)
local notation "T" => Localization J
local notation "b" => Spec.algebraMap A (T) ≫ ferrersChartInclusion K (Nat.succ_pos (k + 1)) E
local notation "Y'" => haimanFerrersOrdered K E (T)
local notation "a'" => haimanFerrersToOrdinary K E (T)
local notation "β" => pullback.snd (b) (nestedHilbertSecondProjection K (k + 1) ((k + 1) + 1))
local notation "L" => Scheme.Modules.pullback (β)
local notation "M" => orderedNestedTwistedDualSheaf K k
local notation "N" => orderedNestedLargerDeterminantDirectImage K k
local notation "M'" => haimanFerrersOrdinaryTwistedDualSheaf K E J
local notation "F'" => (Scheme.Modules.pushforward (a')).obj (structureModule Y')
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] {k : ℕ} (E : FerrersIndex.{u} ((k + 1) + 1))
  (J : Submonoid (CoordinateRing K (ferrersWords E)))
  [IsAlgClosed K] [Flat (isospectralToHilbert K (Nat.succ_pos k))]

/-- The ordinary nested determinant comparison transports to the actual
localized Haiman twisted dual and ordered direct image. -/
def haimanFerrersLocalizedTwistedDualDeterminantIso (e : M ≅ N) : M' ≅ F' :=
  (haimanFerrersTwistedDualPullbackIso K E J).symm ≪≫ (L).mapIso e ≪≫
    haimanFerrersNestedDeterminantDirectImagePullbackScalarIso K E (T)

end QtSelection.Geometry.Character
